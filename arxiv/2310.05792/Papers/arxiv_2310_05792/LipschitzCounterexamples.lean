module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.RateBounds
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm
public import Papers.arxiv_2310_05792.TermBounds

import Papers.arxiv_2310_05792.LipschitzCounterexampleTree
import Papers.arxiv_2310_05792.LipschitzCounterexampleDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Sharpness Counterexamples for Parameterwise Loss Lipschitzness

This module constructs an explicit Markovian performative prediction model `(ℓ, D, T)` on
`EuclideanSpace ℝ (Fin 1)` and binary sample space `Bool` demonstrating that parameterwise
Lipschitz continuity of the instantaneous loss (`HasLipschitzLoss`, Assumption E.1) cannot be
omitted from either the conditional epoch-bias bound (`lem:bound_term_2`, Appendix C Lemma C.2,
and `lem:bound_four_terms`, Section 4 Lemma 4.2) or the main convergence rate theorem (`thm1`,
Section 3 Theorem 3.1) of Haitong Liu, Qiang Li, and Hoi-To Wai, *Two-timescale Derivative Free
Optimization for Performative Prediction with Markovian Data* (`arXiv:2310.05792v1`) when
`0 < lam < 1` and `0 < ρ < 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_05792.counterexample_lemmaC2_missing_lipschitzLoss`: refutes Lemma C.2
  (`appendix.tex`) and Lemma 4.2 (`proof_outline.tex`) for every threshold pair `(t₁, t₂)` under
  Assumptions 3.1–3.5
  alone when `0 < lam < 1` and `0 < ρ < 1` without `HasLipschitzLoss`.
* `Papers.arxiv_2310_05792.counterexample_thm1_missing_lipschitzLoss`: refutes Theorem 3.1
  (`main_results.tex`) for every threshold `t₀` under Assumptions 3.1–3.5 alone
  when `0 < lam < 1` and `0 < ρ < 1` without `HasLipschitzLoss`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `appendix.tex`, `\label{lem:bound_term_2}` (Lemma C.2, lines 105–232) and `proof_outline.tex`,
  `\label{lem:bound_four_terms}` (Lemma 4.2, lines 89–115):
  `counterexample_lemmaC2_missing_lipschitzLoss`.
* `main_results.tex`, `\label{thm1}` (Theorem 3.1, lines 45–66):
  `counterexample_thm1_missing_lipschitzLoss`.

## Formalization notes

Documents the sharpness discrepancy in `appendix.tex` Lemma C.2, `proof_outline.tex` Lemma 4.2,
and `main_results.tex` Theorem 3.1, which omit Assumption E.1 from their
formal statements when `λ ∈ (0, 1)`.
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

private lemma innerTrajKernel_lyapVClamp_le {k m₀ : ℕ} (hk : 1 ≤ k) (hm₀_pos : 1 ≤ m₀)
    (hm₀_eq : m₀ + 1 = ceTau k) (R : ℝ) (hR_nn : 0 ≤ R) (ω : Π n, OuterX 1 Bool n)
    (hω0 : ω 0 = (0, false)) (hR_ge : |(dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0| +
      1 ≤ R)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    let θ := dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω
    let z₀ := dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω
    ∫ zSeq, lyapVClamp R ((epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
      (u : EuclideanSpace ℝ (Fin 1)) zSeq (ceTau k)).ofLp 0)
      ∂innerTrajKernel hasSmoothKernel_ceLipKernel ceLipLoss
        hasBoundedLoss_ceLipLoss.measurable_uncurry (ceDelta k) (ceEta k) ceLam (ceTau k)
        (θ, u, z₀) ≤
      (1 - (3 / 1000) * (ceEta k / ceDelta k)) * lyapV (θ.ofLp 0) +
        (6 / 100) * (ceEta k / ceDelta k) := by
  intro θ z₀
  let Pu := innerTrajKernel hasSmoothKernel_ceLipKernel ceLipLoss
    hasBoundedLoss_ceLipLoss.measurable_uncurry (ceDelta k) (ceEta k) ceLam (ceTau k) (θ, u, z₀)
  let it : (ℕ → Bool) → ℕ → EuclideanSpace ℝ (Fin 1) :=
    epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
      (u : EuclideanSpace ℝ (Fin 1))
  let g : (EuclideanSpace ℝ (Fin 1) × Bool) → Bool → ℝ := fun st zNext ↦
    lyapVClamp R ((st.1 - (ceEta k * ceLam ^ (ceTau k - (m₀ + 1))) •
      onePointGradEst ceLipLoss (ceDelta k) st.1 (u : EuclideanSpace ℝ (Fin 1)) zNext).ofLp 0)
  have hg_meas : StronglyMeasurable (Function.uncurry g) := by
    have hgrad := measurable_onePointGradEst
      hasBoundedLoss_ceLipLoss.measurable_uncurry (ceDelta k)
    have harg : Measurable fun q : (EuclideanSpace ℝ (Fin 1) × Bool) × Bool ↦
        (q.1.1, (u : EuclideanSpace ℝ (Fin 1)), q.2) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    have hsub : Measurable fun q : (EuclideanSpace ℝ (Fin 1) × Bool) × Bool ↦
        q.1.1 - (ceEta k * ceLam ^ (ceTau k - (m₀ + 1))) •
          onePointGradEst ceLipLoss (ceDelta k) q.1.1 (u : EuclideanSpace ℝ (Fin 1)) q.2 :=
      (measurable_fst.comp measurable_fst).sub
        (Measurable.const_smul (hgrad.comp harg) (ceEta k * ceLam ^ (ceTau k - (m₀ + 1))))
    exact ((measurable_lyapVClamp R).comp
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp hsub)).stronglyMeasurable
  have hg_bdd : ∃ C : ℝ, ∀ st z', ‖g st z'‖ ≤ C :=
    ⟨2 * Real.exp (32 * R), fun st z' ↦ by
      rw [Real.norm_eq_abs]; exact abs_lyapVClamp_le hR_nn _⟩
  have hf_eq_g (zSeq : ℕ → Bool) :
      lyapVClamp R ((epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
        (u : EuclideanSpace ℝ (Fin 1)) zSeq (ceTau k)).ofLp 0) =
      g (it zSeq m₀, zSeq m₀) (zSeq (m₀ + 1)) := by
    dsimp [g, it]
    rw [← hm₀_eq, epochIterate_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [hf_eq_g]
  rw [integral_innerTrajKernel_step hasSmoothKernel_ceLipKernel ceLipLoss
    hasBoundedLoss_ceLipLoss.measurable_uncurry (ceDelta k) (ceEta k) ceLam (ceTau k) m₀
    θ u z₀ hg_meas hg_bdd]
  have hinner_zSeq (zSeq : ℕ → Bool) :
      ∫ z', g (it zSeq m₀, zSeq m₀) z'
        ∂ceLipKernel (it zSeq m₀ + ceDelta k • (u : EuclideanSpace ℝ (Fin 1))) (zSeq m₀) ≤
        (1 - (3 / 1000) * (ceEta k / ceDelta k)) * lyapV (θ.ofLp 0) +
          (6 / 100) * (ceEta k / ceDelta k) := by
    let θNext : Bool → EuclideanSpace ℝ (Fin 1) := fun z' ↦
      it zSeq m₀ - (ceEta k * ceLam ^ (ceTau k - (m₀ + 1))) •
        onePointGradEst ceLipLoss (ceDelta k) (it zSeq m₀) (u : EuclideanSpace ℝ (Fin 1)) z'
    let Δ : Bool → ℝ := fun z' ↦ (θNext z').ofLp 0 - θ.ofLp 0
    have hΔ_abs (z' : Bool) : |Δ z'| ≤ (4 / 3 * ceG) * (ceEta k / ceDelta k) := by
      have hiter_eq : θNext z' = epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k)
          θ (u : EuclideanSpace ℝ (Fin 1)) (Function.update zSeq (m₀ + 1) z') (m₀ + 1) := by
        rw [epochIterate_succ]
        have hpref := epochIterate_eq_of_prefix ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k)
          θ (u : EuclideanSpace ℝ (Fin 1)) (z₁ := zSeq) (z₂ := Function.update zSeq (m₀ + 1) z')
          (m := m₀) (fun j _ hjm ↦ (Function.update_of_ne (by omega) z' zSeq).symm)
        dsimp [θNext, it]; rw [hpref, Function.update_self]
      dsimp [Δ]; rw [hiter_eq]
      exact epochIterate_sub_ofLp_le k (m₀ + 1) (by omega) θ u _
    have hV_eq (z' : Bool) : g (it zSeq m₀, zSeq m₀) z' = lyapV (θ.ofLp 0 + Δ z') := by
      have h1 : |Δ z'| ≤ 1 := by
        refine (hΔ_abs z').trans ?_
        have hr := ceEta_div_ceDelta_le_one k
        have hr_nn : 0 ≤ ceEta k / ceDelta k := div_pos (ceEta_pos k) (ceDelta_pos k) |>.le
        have hG : 4 / 3 * ceG ≤ 1 := by rw [ceG_def, ceB_def, ceEps_def]; norm_num
        have hG_nn : 0 ≤ 4 / 3 * ceG := by have := ceG_pos; positivity
        calc
          (4 / 3 * ceG) * (ceEta k / ceDelta k) ≤ 1 * 1 := mul_le_mul hG hr hr_nn zero_le_one
          _ = 1 := one_mul 1
      have habs_next : |((θNext z').ofLp 0)| ≤ R := by
        have htri := abs_add_le (Δ z') (θ.ofLp 0)
        have heq : Δ z' + θ.ofLp 0 = (θNext z').ofLp 0 := by dsimp [Δ]; ring
        rw [heq] at htri; linarith
      change lyapVClamp R ((θNext z').ofLp 0) = lyapV (θ.ofLp 0 + Δ z')
      rw [lyapVClamp_eq_of_abs_le habs_next]
      congr 1
      dsimp [Δ]
      ring
    have halign := histOfInner_state hk ω hω0 u zSeq m₀ (by omega)
    let hLast := histOfInner k (histOf ω (epochPrefixSum k)) u zSeq m₀
    have hN_idx : stepIdx (epochPrefixSum k + m₀) = (k, m₀) :=
      stepIdx_epochPrefixSum_add k m₀ (by omega)
    let qm : ℝ := (it zSeq m₀ + ceDelta k • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0
    have hq_last : queryX (epochPrefixSum k + m₀) hLast = qm := by
      rw [queryX_def, queryXOfState_def, hN_idx]
      dsimp only [qm, it]
      rw [halign.2.1, halign.2.2.2, uSign_dirToBool]
      rfl
    have hts_ge := targetSign_mul_ge_of_mem_targetInterval
      (levelVal_mem_targetInterval (epochPrefixSum k + m₀) hLast)
    have hts_eq : targetSign ((buildLevelData (epochPrefixSum k + m₀)).state hLast) =
        zSign (zSeq m₀) * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 *
          (if 0 ≤ θ.ofLp 0 then (1 : ℝ) else -1) := by
      rw [targetSign_def]
      rw [halign.1, halign.2.2.1 hm₀_pos, halign.2.2.2, uSign_dirToBool]
    let sgn : ℝ := if 0 ≤ θ.ofLp 0 then 1 else -1
    let r : ℝ := ceEta k / ceDelta k
    have hr_pos : 0 < r := div_pos (ceEta_pos k) (ceDelta_pos k)
    have hb_good : 3 / 4 * ceB ≤
        sgn * (zSign (zSeq m₀) * cePerturb qm * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0) := by
      rw [← hq_last, cePerturb_queryX]
      rw [hts_eq] at hts_ge
      have heq : sgn * (zSign (zSeq m₀) *
            ((buildLevelData (epochPrefixSum k + m₀)).val hLast) *
            (u : EuclideanSpace ℝ (Fin 1)).ofLp 0) =
          (zSign (zSeq m₀) * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 * sgn) *
            ((buildLevelData (epochPrefixSum k + m₀)).val hLast) := by ring
      rw [heq]; exact hts_ge
    have hΔg_drift : sgn * Δ (zSeq m₀) ≤ -(3 / 4 * ceB - 1 / 3 * ceG - ceEps) * r := by
      have hpref_le : |(it zSeq m₀).ofLp 0 - θ.ofLp 0| ≤ (1 / 3 * ceG) * r :=
        epochIterate_prefix_sub_ofLp_le k m₀ hm₀_eq θ u zSeq
      have hstep_eq : Δ (zSeq m₀) = ((it zSeq m₀).ofLp 0 - θ.ofLp 0) -
          r * (ceEps * Real.sin qm + zSign (zSeq m₀) * cePerturb qm) *
            (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 := by
        have hqm_eq : (it zSeq m₀).ofLp 0 + ceDelta k * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 =
            qm := rfl
        have hgrad_0 :
            (onePointGradEst ceLipLoss (ceDelta k) (it zSeq m₀)
              (u : EuclideanSpace ℝ (Fin 1)) (zSeq m₀)).ofLp 0 =
              (1 / ceDelta k) * (ceEps * Real.sin qm + zSign (zSeq m₀) * cePerturb qm) *
                (u : EuclideanSpace ℝ (Fin 1)).ofLp 0 := by
          rw [onePointGradEst_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            ceLipLoss_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqm_eq]
          simp only [Nat.cast_one]; ring
        have hnext_0 :
            (θNext (zSeq m₀)).ofLp 0 =
              (it zSeq m₀).ofLp 0 -
                (ceEta k * ceLam ^ (ceTau k - (m₀ + 1))) *
                  (onePointGradEst ceLipLoss (ceDelta k) (it zSeq m₀)
                    (u : EuclideanSpace ℝ (Fin 1)) (zSeq m₀)).ofLp 0 := rfl
        dsimp [Δ, r]
        rw [hnext_0, hgrad_0, hm₀_eq, Nat.sub_self, pow_zero, mul_one]
        ring
      have hu1 : |(u : EuclideanSpace ℝ (Fin 1)).ofLp 0| = 1 := by
        rw [← norm_fin1_eq_abs]; exact norm_eq_of_mem_sphere u
      have hs_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsin_le : |ceEps * Real.sin qm * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0| ≤ ceEps := by
        rw [abs_mul, abs_mul, abs_of_pos ceEps_pos, hu1, mul_one]
        exact mul_le_of_le_one_right ceEps_pos.le (Real.abs_sin_le_one _)
      have h1 : sgn * ((it zSeq m₀).ofLp 0 - θ.ofLp 0) ≤ (1 / 3 * ceG) * r :=
        (le_abs_self _).trans (by rw [abs_mul, hs_abs, one_mul]; exact hpref_le)
      have h2 : -sgn * (r * (ceEps * Real.sin qm * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0)) ≤
          ceEps * r := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg, hs_abs, one_mul, abs_mul, abs_of_pos hr_pos, mul_comm r]
        exact mul_le_mul_of_nonneg_right hsin_le hr_pos.le
      have h3 : (3 / 4 * ceB) * r ≤
          sgn * (r * (zSign (zSeq m₀) * cePerturb qm * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0))
            := by
        rw [show sgn * (r * (zSign (zSeq m₀) * cePerturb qm *
            (u : EuclideanSpace ℝ (Fin 1)).ofLp 0)) =
          r * (sgn * (zSign (zSeq m₀) * cePerturb qm *
            (u : EuclideanSpace ℝ (Fin 1)).ofLp 0)) by ring, mul_comm (3 / 4 * ceB)]
        exact mul_le_mul_of_nonneg_left hb_good hr_pos.le
      have hcomb : sgn * Δ (zSeq m₀) = sgn * ((it zSeq m₀).ofLp 0 - θ.ofLp 0) +
          (-sgn * (r * (ceEps * Real.sin qm * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0))) -
          sgn * (r * (zSign (zSeq m₀) * cePerturb qm * (u : EuclideanSpace ℝ (Fin 1)).ofLp 0))
            := by
        rw [hstep_eq]; ring
      rw [hcomb]; linarith
    rw [integral_ceLipKernel, hV_eq (zSeq m₀), hV_eq (!zSeq m₀)]
    exact lyapV_one_step_drift (div_pos (ceEta_pos k) (ceDelta_pos k))
      (ceEta_div_ceDelta_le_one k) (hΔ_abs (zSeq m₀)) (hΔ_abs (!zSeq m₀)) hΔg_drift
  have hint_lhs : Integrable (fun zSeq : ℕ → Bool ↦
      ∫ z', g (it zSeq m₀, zSeq m₀) z'
        ∂ceLipKernel (it zSeq m₀ +
          ceDelta k • (u : EuclideanSpace ℝ (Fin 1))) (zSeq m₀)) Pu := by
    have heq : (fun zSeq : ℕ → Bool ↦
        ∫ z', g (it zSeq m₀, zSeq m₀) z'
          ∂ceLipKernel (it zSeq m₀ + ceDelta k • (u : EuclideanSpace ℝ (Fin 1))) (zSeq m₀)) =
        fun zSeq ↦ (15 / 16) * g (it zSeq m₀, zSeq m₀) (zSeq m₀) +
          (1 / 16) * g (it zSeq m₀, zSeq m₀) (!zSeq m₀) := by
      ext zSeq; exact integral_ceLipKernel _ (zSeq m₀) _
    rw [heq]
    have hm_it : Measurable fun zSeq : ℕ → Bool ↦ it zSeq m₀ :=
      (measurable_epochIterate hasBoundedLoss_ceLipLoss.measurable_uncurry
        (ceDelta k) (ceEta k) ceLam (ceTau k) m₀).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hm1 : Measurable fun zSeq : ℕ → Bool ↦ g (it zSeq m₀, zSeq m₀) (zSeq m₀) := by
      change Measurable
        (Function.uncurry g ∘ fun zSeq : ℕ → Bool ↦ ((it zSeq m₀, zSeq m₀), zSeq m₀))
      exact hg_meas.measurable.comp
        ((hm_it.prodMk (measurable_pi_apply m₀)).prodMk (measurable_pi_apply m₀))
    have hnot : Measurable fun b : Bool ↦ !b := measurable_of_countable _
    have hm2 : Measurable fun zSeq : ℕ → Bool ↦ g (it zSeq m₀, zSeq m₀) (!zSeq m₀) := by
      change Measurable
        (Function.uncurry g ∘ fun zSeq : ℕ → Bool ↦ ((it zSeq m₀, zSeq m₀), !zSeq m₀))
      exact hg_meas.measurable.comp
        ((hm_it.prodMk (measurable_pi_apply m₀)).prodMk (hnot.comp (measurable_pi_apply m₀)))
    have hg_le : ∀ st z', |g st z'| ≤ 2 * Real.exp (32 * R) :=
      fun st z' ↦ abs_lyapVClamp_le hR_nn _
    have h_mul15 : ∀ y : ℝ, |y| ≤ 2 * Real.exp (32 * R) →
        ‖(15 / 16 : ℝ) * y‖ ≤ 2 * Real.exp (32 * R) := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 16)]
      linarith [abs_nonneg y]
    have h_mul1 : ∀ y : ℝ, |y| ≤ 2 * Real.exp (32 * R) →
        ‖(1 / 16 : ℝ) * y‖ ≤ 2 * Real.exp (32 * R) := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      linarith [abs_nonneg y]
    have hint1 : Integrable (fun zSeq : ℕ → Bool ↦
        (15 / 16 : ℝ) * g (it zSeq m₀, zSeq m₀) (zSeq m₀)) Pu :=
      Integrable.of_bound (hm1.const_mul _).aestronglyMeasurable
        (2 * Real.exp (32 * R))
        (Filter.Eventually.of_forall fun zSeq ↦ h_mul15 _ (hg_le _ _))
    have hint2 : Integrable (fun zSeq : ℕ → Bool ↦
        (1 / 16 : ℝ) * g (it zSeq m₀, zSeq m₀) (!zSeq m₀)) Pu :=
      Integrable.of_bound (hm2.const_mul _).aestronglyMeasurable
        (2 * Real.exp (32 * R))
        (Filter.Eventually.of_forall fun zSeq ↦ h_mul1 _ (hg_le _ _))
    exact hint1.add hint2
  have hint_const : Integrable
      (fun _ : ℕ → Bool ↦ (1 - (3 / 1000) * (ceEta k / ceDelta k)) * lyapV (θ.ofLp 0) +
        (6 / 100) * (ceEta k / ceDelta k)) Pu :=
    integrable_const _
  have hint_le :
      ∫ zSeq, ∫ z', g (it zSeq m₀, zSeq m₀) z'
        ∂ceLipKernel (it zSeq m₀ + ceDelta k • (u : EuclideanSpace ℝ (Fin 1))) (zSeq m₀)
        ∂Pu ≤
      ∫ _ : ℕ → Bool,
        ((1 - (3 / 1000) * (ceEta k / ceDelta k)) * lyapV (θ.ofLp 0) +
          (6 / 100) * (ceEta k / ceDelta k)) ∂Pu :=
    integral_mono hint_lhs hint_const hinner_zSeq
  refine hint_le.trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma integral_lyapV_succ_le {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (k + 1) ω).ofLp 0) ∂ceTrajMeasure ≤
      (1 - (3 / 1000) * (ceEta k / ceDelta k)) *
        (∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) ∂ceTrajMeasure) +
        (6 / 100) * (ceEta k / ceDelta k) := by
  have hτ2 : 2 ≤ ceTau k := ceTau_ge_two_of_pos hk
  let m₀ : ℕ := ceTau k - 1
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_eq : m₀ + 1 = ceTau k := by omega
  let R : ℝ := (k : ℝ) + 2
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  let f : (EuclideanSpace ℝ (Fin 1) × Bool) → OuterX 1 Bool (k + 1) → ℝ := fun st p ↦
    lyapVClamp R ((epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) st.1
      (p.1 : EuclideanSpace ℝ (Fin 1)) p.2 (ceTau k)).ofLp 0)
  have hf_meas : Measurable (Function.uncurry f) := by
    have hit := measurable_epochIterate hasBoundedLoss_ceLipLoss.measurable_uncurry
      (ceDelta k) (ceEta k) ceLam (ceTau k) (ceTau k)
    have harg : Measurable fun q : (EuclideanSpace ℝ (Fin 1) × Bool) × OuterX 1 Bool (k + 1) ↦
        (q.1.1, (q.2.1 : EuclideanSpace ℝ (Fin 1)), q.2.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    exact (measurable_lyapVClamp R).comp
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp (hit.comp harg))
  have hf_bdd : ∃ C : ℝ, ∀ st p, |f st p| ≤ C :=
    ⟨2 * Real.exp (32 * R), fun st p ↦ abs_lyapVClamp_le hR_nn _⟩
  have hdis := disintegrate_outerEpoch (Measure.dirac (0, false))
    hasSmoothKernel_ceLipKernel ceLipLoss hasBoundedLoss_ceLipLoss.measurable_uncurry
    ceDelta ceEta ceLam ceTau k hf_meas hf_bdd
  rw [← ceTrajMeasure_def] at hdis
  have hinner_ω (ω : Π n, OuterX 1 Bool n) (hω0 : ω 0 = (0, false)) :
      ∫ p, f (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
        dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω) p
        ∂outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
          hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k
          (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
            dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω) ≤
        (1 - (3 / 1000) * (ceEta k / ceDelta k)) *
          lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) +
          (6 / 100) * (ceEta k / ceDelta k) := by
    let θ := dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω
    let z₀ := dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω
    have hθ_abs : |θ.ofLp 0| ≤ (k : ℝ) := abs_dfoTheta_ofLp_le ω hω0 k
    have hf_int_ep : Integrable (fun p : OuterX 1 Bool (k + 1) ↦ f (θ, z₀) p)
        (outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
          hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k (θ, z₀)) :=
      Integrable.of_bound
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (2 * Real.exp (32 * R)) (Filter.Eventually.of_forall fun p ↦ abs_lyapVClamp_le hR_nn _)
    rw [integral_outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
      hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k θ z₀ hf_int_ep]
    have h_u_bound (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      innerTrajKernel_lyapVClamp_le hk hm₀_pos hm₀_eq R hR_nn ω hω0
        (by dsimp [R]; linarith) u
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simp⟩
    have hunif := uniformSphereMeasure_eq_of_finrank_eq_one
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) e₁
    rw [hunif, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
    have h_half : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [h_half]
    linarith [h_u_bound e₁, h_u_bound (-e₁)]
  have hint_inner : Integrable (fun ω ↦ ∫ p, f (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
        dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω) p
      ∂outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
        hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
          dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω)) ceTrajMeasure :=
    Integrable.of_bound
      (hf_meas.stronglyMeasurable.integral_kernel_prod_right.comp_measurable
        ((dfoTheta_measurable hasBoundedLoss_ceLipLoss.measurable_uncurry
          ceDelta ceEta ceLam ceTau k).prodMk
          (dfoState_measurable hasBoundedLoss_ceLipLoss.measurable_uncurry
            ceDelta ceEta ceLam ceTau k))).aestronglyMeasurable
      (2 * Real.exp (32 * R))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h_int := norm_integral_le_of_norm_le
          (integrable_const (2 * Real.exp (32 * R)) :
            Integrable (fun _ : OuterX 1 Bool (k + 1) ↦ 2 * Real.exp (32 * R))
              (outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
                hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k
                (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
                  dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω)))
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs]
            exact abs_lyapVClamp_le hR_nn ((epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam
              (ceTau k) (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)
              (p.1 : EuclideanSpace ℝ (Fin 1)) p.2 (ceTau k)).ofLp 0))
        have h_eq :
            (∫ _ : OuterX 1 Bool (k + 1), 2 * Real.exp (32 * R)
              ∂outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
                hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k
                (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
                  dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω)) = 2 * Real.exp (32 * R) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact h_int.trans_eq h_eq)
  have hint_vk := integrable_lyapV_dfoTheta k
  have hcongr_k1 :
      ∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (k + 1) ω).ofLp 0) ∂ceTrajMeasure =
      ∫ ω, f (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
        dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω) (ω (k + 1)) ∂ceTrajMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_eval_zero_ceTrajMeasure] with ω hω0
    dsimp [f]
    rw [dfoTheta_succ, dfoEpochSum_def, ← epochIterate_tau_eq_sub_smul_epochGradSum,
      dfoDir_def, dfoInnerZ_def]
    have habs : |(dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (k + 1) ω).ofLp 0| ≤ R := by
      have := abs_dfoTheta_ofLp_le ω hω0 (k + 1); push_cast at this; dsimp [R]; linarith
    rw [dfoTheta_succ, dfoEpochSum_def, ← epochIterate_tau_eq_sub_smul_epochGradSum,
      dfoDir_def, dfoInnerZ_def] at habs
    exact (lyapVClamp_eq_of_abs_le habs).symm
  rw [hcongr_k1, hdis]
  have hmono : ∫ ω, ∫ p, f (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
        dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω) p
      ∂outerEpochKernel hasSmoothKernel_ceLipKernel ceLipLoss
        hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau k
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω,
          dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω) ∂ceTrajMeasure ≤
      ∫ ω, ((1 - (3 / 1000) * (ceEta k / ceDelta k)) *
        lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) +
        (6 / 100) * (ceEta k / ceDelta k)) ∂ceTrajMeasure := by
    refine integral_mono_ae hint_inner ((hint_vk.const_mul _).add (integrable_const _)) ?_
    filter_upwards [ae_eval_zero_ceTrajMeasure] with ω hω0
    exact hinner_ω ω hω0
  refine hmono.trans_eq ?_
  rw [integral_add (hint_vk.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_lyapV_le_twenty (k : ℕ) :
    ∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) ∂ceTrajMeasure ≤ 20 := by
  induction k with
  | zero =>
    have hcongr :
        ∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 0 ω).ofLp 0) ∂ceTrajMeasure =
        ∫ _ : Π n, OuterX 1 Bool n, (2 : ℝ) ∂ceTrajMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_eval_zero_ceTrajMeasure] with ω hω0
      simp [hω0, lyapV_zero]
    rw [hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hle :
          ∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 1 ω).ofLp 0) ∂ceTrajMeasure ≤
          ∫ _ : Π n, OuterX 1 Bool n, (4 : ℝ) ∂ceTrajMeasure := by
        refine integral_mono_ae (integrable_lyapV_dfoTheta 1) (integrable_const _) ?_
        filter_upwards [ae_eval_zero_ceTrajMeasure] with ω hω0
        have hθ0 : dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 0 ω = 0 := by
          rw [dfoTheta_zero, hω0]
        have hθ1_norm : ‖dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 1 ω‖ ≤ 1 / 100 := by
          rw [dfoTheta_succ, hθ0, zero_sub, norm_neg, norm_smul,
            Real.norm_of_nonneg (ceEta_pos 0).le]
          have hsum := norm_dfoEpochSum_le hasBoundedLoss_ceLipLoss (ceDelta_pos 0)
            ceLam_pos.le ceLam_lt_one (ℓ := ceLipLoss) (η := ceEta) (τ := ceTau) ω
          have h0_eq : ceEta 0 * (((1 : ℝ) * ceG / ceDelta 0) / (1 - ceLam)) =
              ((1 : ℝ) * ceG / 1) / (1 - ceLam) := by
            rw [ceEta_def, ceDelta_def, powerStepSize_apply, powerStepSize_apply]
            simp
          calc
            ceEta 0 * ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau 0 ω‖
                ≤ ceEta 0 * (((1 : ℝ) * ceG / ceDelta 0) / (1 - ceLam)) :=
                  mul_le_mul_of_nonneg_left (by simpa using hsum) (ceEta_pos 0).le
            _ = ((1 : ℝ) * ceG / 1) / (1 - ceLam) := h0_eq
            _ ≤ 1 / 100 := by rw [ceG_def, ceB_def, ceEps_def, ceLam_def]; norm_num
        have hθ1_abs : |(dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 1 ω).ofLp 0| ≤ 1 / 100 := by
          rw [← norm_fin1_eq_abs]; exact hθ1_norm
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have := exp_le_one_add_add_two_sq (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2); linarith
        have h1 : Real.exp (32 * (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 1 ω).ofLp 0) ≤ 2 :=
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hθ1_abs).2])).trans hexp_half
        have h2 : Real.exp (-32 * (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau 1 ω).ofLp 0) ≤ 2 :=
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hθ1_abs).1])).trans hexp_half
        rw [lyapV_def]; linarith
      have h4_eq : (∫ _ : Π n, OuterX 1 Bool n, (4 : ℝ) ∂ceTrajMeasure) = 4 := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    · have h1m : 0 ≤ 1 - (3 / 1000) * (ceEta k / ceDelta k) := by
        have := ceEta_div_ceDelta_le_one k; linarith
      calc
        ∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (k + 1) ω).ofLp 0) ∂ceTrajMeasure
            ≤ (1 - (3 / 1000) * (ceEta k / ceDelta k)) *
                (∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0)
                  ∂ceTrajMeasure) + (6 / 100) * (ceEta k / ceDelta k) :=
              integral_lyapV_succ_le hk
        _ ≤ (1 - (3 / 1000) * (ceEta k / ceDelta k)) * 20 +
              (6 / 100) * (ceEta k / ceDelta k) :=
              add_le_add_left (mul_le_mul_of_nonneg_left ih h1m) _
        _ = 20 := by ring

/-! ### 5. Asymptotic Stationarity Lower Bound and Main Counterexamples -/

private lemma lyapV_ge_of_abs_gt_half {x : ℝ} (hx : 1 / 2 < |x|) : (65536 : ℝ) ≤ lyapV x := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp16 : (65536 : ℝ) ≤ Real.exp 16 := by
    have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by simp [← Real.exp_nat_mul]
    rw [h16]
    calc
      (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
      _ ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) hexp1 16
  rcases lt_abs.mp hx with hpos | hneg
  · exact hexp16.trans ((Real.exp_le_exp.mpr (by linarith)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le))
  · exact hexp16.trans ((Real.exp_le_exp.mpr (by linarith)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le))

private lemma norm_gradient_perfRisk_ceLipLoss_sq (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (perfRisk ceLipLoss ceLipDist) θ‖ ^ 2 = ceEps ^ 2 * Real.cos (θ.ofLp 0) ^ 2 := by
  rw [gradient_perfRisk_ceLipLoss, norm_smul, Real.norm_eq_abs,
    show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one, sq_abs, mul_pow]

private lemma norm_gradient_perfRisk_ceLipLoss_sq_le (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (perfRisk ceLipLoss ceLipDist) θ‖ ^ 2 ≤ ceEps ^ 2 := by
  rw [norm_gradient_perfRisk_ceLipLoss_sq]
  have hcos : Real.cos (θ.ofLp 0) ^ 2 ≤ 1 := by
    nlinarith [Real.neg_one_le_cos (θ.ofLp 0), Real.cos_le_one (θ.ofLp 0)]
  nlinarith [sq_nonneg ceEps]

private lemma norm_gradient_perfRisk_ceLipLoss_le (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (perfRisk ceLipLoss ceLipDist) θ‖ ≤ ceEps := by
  rw [gradient_perfRisk_ceLipLoss, norm_smul, Real.norm_eq_abs,
    show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one,
    abs_mul, abs_of_pos ceEps_pos]
  exact mul_le_of_le_one_right ceEps_pos.le (Real.abs_cos_le_one _)

private lemma norm_gradient_perfRisk_ceLipLoss_sq_ge_of_abs_le_half
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : |θ.ofLp 0| ≤ 1 / 2) :
    ceEps ^ 2 / 4 ≤ ‖gradient (perfRisk ceLipLoss ceLipDist) θ‖ ^ 2 := by
  rw [norm_gradient_perfRisk_ceLipLoss_sq]
  have hsq : θ.ofLp 0 ^ 2 ≤ 1 / 4 := by have := abs_le.mp hθ; nlinarith
  have hcos1 : 1 / 2 ≤ Real.cos (θ.ofLp 0) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ.ofLp 0)]
  have hcos2 : 1 / 4 ≤ Real.cos (θ.ofLp 0) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ceEps]

private lemma expected_gradNormSq_ge (k : ℕ) :
    ceEps ^ 2 / 8 ≤
      ∫ ω, ‖gradient (perfRisk ceLipLoss ceLipDist)
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2 ∂ceTrajMeasure := by
  let indGood : ℝ → ℝ := fun x ↦ if |x| ≤ 1 / 2 then 1 else 0
  have hind_meas : Measurable indGood :=
    Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      measurable_const measurable_const
  have hind_int : Integrable
      (fun ω ↦ indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0)) ceTrajMeasure :=
    Integrable.of_bound
      (hind_meas.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
        (dfoTheta_measurable hasBoundedLoss_ceLipLoss.measurable_uncurry
          ceDelta ceEta ceLam ceTau k))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by dsimp [indGood]; split_ifs <;> norm_num)
  have hgrad_int : Integrable
      (fun ω ↦ ‖gradient (perfRisk ceLipLoss ceLipDist)
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2) ceTrajMeasure :=
    Integrable.of_bound
      (((isSmoothPerfRisk_ceLipLoss.lipschitzWith_gradient.continuous.measurable.comp
        (dfoTheta_measurable hasBoundedLoss_ceLipLoss.measurable_uncurry
          ceDelta ceEta ceLam ceTau k)).norm).pow_const 2).aestronglyMeasurable
      (ceEps ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_gradient_perfRisk_ceLipLoss_sq_le _)
  have hint_vk := integrable_lyapV_dfoTheta k
  have h1_pw : ∀ ω, (1 : ℝ) ≤
      indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) +
        lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) / 65536 := by
    intro ω
    dsimp [indGood]
    split_ifs with h
    · have := lyapV_nonneg ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0); linarith
    · push Not at h; have := lyapV_ge_of_abs_gt_half h; linarith
  have h1_int := integral_mono (integrable_const (1 : ℝ))
    (hind_int.add (hint_vk.div_const 65536)) h1_pw
  have h_add_eq :
      (∫ ω, (indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) +
        lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) / 65536)
        ∂ceTrajMeasure) =
      (∫ ω, indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) ∂ceTrajMeasure) +
        (∫ ω, lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) ∂ceTrajMeasure) /
          65536 := by
    rw [integral_add hind_int (hint_vk.div_const 65536), integral_div]
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1_int
  change (1 : ℝ) ≤
    ∫ ω, (indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) +
      lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) / 65536)
      ∂ceTrajMeasure at h1_int
  rw [h_add_eq] at h1_int
  have hV_le := integral_lyapV_le_twenty k
  have hind_ge : (1 / 2 : ℝ) ≤
      ∫ ω, indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) ∂ceTrajMeasure := by
    linarith
  have h2_pw : ∀ ω,
      (ceEps ^ 2 / 4) * indGood ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0) ≤
        ‖gradient (perfRisk ceLipLoss ceLipDist)
          (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2 := by
    intro ω
    dsimp [indGood]
    split_ifs with h
    · rw [mul_one]; exact norm_gradient_perfRisk_ceLipLoss_sq_ge_of_abs_le_half h
    · rw [mul_zero]; exact sq_nonneg _
  have h2_int := integral_mono (hind_int.const_mul (ceEps ^ 2 / 4)) hgrad_int h2_pw
  rw [integral_const_mul] at h2_int
  nlinarith [sq_nonneg ceEps]

private lemma expected_gradNormSq_le (k : ℕ) :
    ∫ ω, ‖gradient (perfRisk ceLipLoss ceLipDist)
      (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2 ∂ceTrajMeasure ≤ ceEps ^ 2 := by
  have hgrad_int : Integrable
      (fun ω ↦ ‖gradient (perfRisk ceLipLoss ceLipDist)
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2) ceTrajMeasure :=
    Integrable.of_bound
      (((isSmoothPerfRisk_ceLipLoss.lipschitzWith_gradient.continuous.measurable.comp
        (dfoTheta_measurable hasBoundedLoss_ceLipLoss.measurable_uncurry
          ceDelta ceEta ceLam ceTau k)).norm).pow_const 2).aestronglyMeasurable
      (ceEps ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_gradient_perfRisk_ceLipLoss_sq_le _)
  refine (integral_mono hgrad_int (integrable_const (ceEps ^ 2))
    fun ω ↦ norm_gradient_perfRisk_ceLipLoss_sq_le _).trans_eq ?_
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma gradNormSqSum_ge (t : ℕ) :
    (ceEps ^ 2 / 8) * (1 + (t : ℝ)) ≤
      gradNormSqSum ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t := by
  rw [gradNormSqSum_def]
  calc
    (ceEps ^ 2 / 8) * (1 + (t : ℝ))
        = ∑ _k ∈ Finset.range (t + 1), (ceEps ^ 2 / 8) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ k ∈ Finset.range (t + 1),
          ∫ ω, ‖gradient (perfRisk ceLipLoss ceLipDist)
            (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2 ∂ceTrajMeasure :=
          Finset.sum_le_sum fun k _ ↦ expected_gradNormSq_ge k

private lemma avgGradNormSq_ge (t : ℕ) :
    ceEps ^ 2 / 8 ≤
      avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t := by
  rw [avgGradNormSq_def]
  have ht : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  calc
    ceEps ^ 2 / 8 = (1 / (1 + (t : ℝ))) * ((ceEps ^ 2 / 8) * (1 + (t : ℝ))) := by
      field_simp [ht.ne']
    _ ≤ (1 / (1 + (t : ℝ))) *
          gradNormSqSum ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t :=
          mul_le_mul_of_nonneg_left (gradNormSqSum_ge t) (by positivity)

private lemma avgGradNormSq_le (t : ℕ) :
    avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t ≤ ceEps ^ 2 := by
  rw [avgGradNormSq_def, gradNormSqSum_def]
  have ht : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hsum : ∑ k ∈ Finset.range (t + 1),
      ∫ ω, ‖gradient (perfRisk ceLipLoss ceLipDist)
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2 ∂ceTrajMeasure ≤
      (1 + (t : ℝ)) * ceEps ^ 2 := by
    calc
      ∑ k ∈ Finset.range (t + 1),
          ∫ ω, ‖gradient (perfRisk ceLipLoss ceLipDist)
            (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)‖ ^ 2 ∂ceTrajMeasure
          ≤ ∑ _k ∈ Finset.range (t + 1), ceEps ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ expected_gradNormSq_le k
      _ = (1 + (t : ℝ)) * ceEps ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc
    (1 / (1 + (t : ℝ))) * ∑ k ∈ Finset.range (t + 1), _
        ≤ (1 / (1 + (t : ℝ))) * ((1 + (t : ℝ)) * ceEps ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ceEps ^ 2 := by field_simp [ht.ne']

private lemma termI3_ce_le (t : ℕ) :
    termI3 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t ≤
      (12 / 5) * ceEps ^ 2 * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) := by
  rw [termI3_def, ← Finset.sum_neg_distrib]
  have hterm (k : ℕ) :
      -(∫ ω, ⟪gradient (perfRisk ceLipLoss ceLipDist)
          (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω),
        (1 - ceLam) • (∑ m ∈ Finset.Icc 1 (ceTau k),
          ceLam ^ (ceTau k - m) • gradient (smoothedPerfRisk ceLipLoss ceLipDist (ceDelta k))
            (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)) -
          gradient (perfRisk ceLipLoss ceLipDist)
            (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)⟫ ∂ceTrajMeasure) ≤
      2 * ceEps ^ 2 * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by
    let gk : (Π n, OuterX 1 Bool n) → EuclideanSpace ℝ (Fin 1) := fun ω ↦
      gradient (perfRisk ceLipLoss ceLipDist) (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)
    let gtk : (Π n, OuterX 1 Bool n) → EuclideanSpace ℝ (Fin 1) := fun ω ↦
      gradient (smoothedPerfRisk ceLipLoss ceLipDist (ceDelta k))
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)
    let Wk : ℝ := ∑ m ∈ Finset.Icc 1 (ceTau k), ceLam ^ (ceTau k - m)
    have hWk : (1 - ceLam) * Wk = 1 - ceLam ^ ceTau k := by
      dsimp [Wk]
      rw [sum_Icc_lam_pow_eq ceLam_lt_one.ne (ceTau k)]
      have h1m : 1 - ceLam ≠ 0 := sub_ne_zero.mpr ceLam_lt_one.ne'
      field_simp [h1m]
    have hvec (ω : Π n, OuterX 1 Bool n) :
        (1 - ceLam) • (∑ m ∈ Finset.Icc 1 (ceTau k), ceLam ^ (ceTau k - m) • gtk ω) - gk ω =
          (1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω := by
      rw [← Finset.sum_smul, smul_smul, hWk, smul_sub, sub_smul, sub_smul, one_smul]
      module
    have hpow_le : ceLam ^ ceTau k ≤ 1 := pow_le_one₀ ceLam_pos.le ceLam_lt_one.le
    have hpow_nn : 0 ≤ ceLam ^ ceTau k := pow_nonneg ceLam_pos.le _
    have hpow_rpow : ceLam ^ ceTau k ≤ (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by
      have hk1 : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        ceLam ^ ceTau k ≤ (max ceRho ceLam) ^ ceTau k :=
          pow_le_pow_left₀ ceLam_pos.le (le_max_right ceRho ceLam) (ceTau k)
        _ ≤ 1 / (1 + (k : ℝ)) := ceMaxPowTau_le k
        _ = (1 + (k : ℝ)) ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
        _ ≤ (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have hdel_eq : ceDelta k = (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by
      rw [ceDelta_def, powerStepSize_apply, one_mul]
    have hpw (ω : Π n, OuterX 1 Bool n) :
        |⟪gk ω, (1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω⟫| ≤
          2 * ceEps ^ 2 * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by
      have hgk : ‖gk ω‖ ≤ ceEps := norm_gradient_perfRisk_ceLipLoss_le _
      have hdiff : ‖gtk ω - gk ω‖ ≤ (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) * ceEps := by
        rw [← hdel_eq]
        exact norm_gradient_smoothedPerfRisk_sub_gradient_le isSmoothPerfRisk_ceLipLoss
          (ceDelta_pos k) _
      have hv : ‖(1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω‖ ≤
          2 * ceEps * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hpow_le),
          Real.norm_of_nonneg hpow_nn]
        have h1 : (1 - ceLam ^ ceTau k) * ‖gtk ω - gk ω‖ ≤
            1 * ((1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) * ceEps) :=
          mul_le_mul (by linarith) hdiff (norm_nonneg _) zero_le_one
        have h2 : ceLam ^ ceTau k * ‖gk ω‖ ≤ (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) * ceEps :=
          mul_le_mul hpow_rpow hgk (norm_nonneg _) (by positivity)
        linarith
      calc
        |⟪gk ω, (1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω⟫|
            ≤ ‖gk ω‖ * ‖(1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω‖ :=
              abs_real_inner_le_norm _ _
        _ ≤ ceEps * (2 * ceEps * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ))) :=
              mul_le_mul hgk hv (norm_nonneg _) ceEps_pos.le
        _ = 2 * ceEps ^ 2 * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by ring
    have hθ_m := dfoTheta_measurable (Z := Bool) hasBoundedLoss_ceLipLoss.measurable_uncurry
      ceDelta ceEta ceLam ceTau k
    have hgk_m : Measurable gk :=
      isSmoothPerfRisk_ceLipLoss.lipschitzWith_gradient.continuous.measurable.comp hθ_m
    have hgtk_cont : Continuous (gradient (smoothedPerfRisk ceLipLoss ceLipDist (ceDelta k))) := by
      have hc1 : ContDiff ℝ 1 (smoothedPerfRisk ceLipLoss ceLipDist (ceDelta k)) :=
        contDiff_smoothedPerfRisk isSmoothPerfRisk_ceLipLoss.continuous (ceDelta_pos k)
      change Continuous fun x ↦
        (toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
          (fderiv ℝ (smoothedPerfRisk ceLipLoss ceLipDist (ceDelta k)) x)
      exact (toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.continuous.comp
        (hc1.continuous_fderiv one_ne_zero)
    have hgtk_m : Measurable gtk := hgtk_cont.measurable.comp hθ_m
    have hdiff_m : Measurable fun ω ↦
        (1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω :=
      ((hgtk_m.sub hgk_m).const_smul (1 - ceLam ^ ceTau k)).sub
        (hgk_m.const_smul (ceLam ^ ceTau k))
    have hint : Integrable (fun ω ↦ -⟪gk ω,
        (1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω⟫) ceTrajMeasure := by
      refine Integrable.of_bound
        ((Continuous.measurable2 continuous_inner hgk_m hdiff_m).neg).aestronglyMeasurable
        (2 * ceEps ^ 2 * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_neg]
      exact hpw ω
    have hcongr_in :
        (∫ ω, ⟪gk ω,
          (1 - ceLam) • (∑ m ∈ Finset.Icc 1 (ceTau k), ceLam ^ (ceTau k - m) • gtk ω) - gk ω⟫
          ∂ceTrajMeasure) =
        ∫ ω, ⟪gk ω, (1 - ceLam ^ ceTau k) • (gtk ω - gk ω) - (ceLam ^ ceTau k) • gk ω⟫
          ∂ceTrajMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrArg (⟪gk ω, ·⟫) (hvec ω))
    rw [hcongr_in, ← integral_neg]
    refine (integral_mono hint (integrable_const _)
      fun ω ↦ (neg_le_abs _).trans (hpw ω)).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc
    ∑ k ∈ Finset.range (t + 1), _
        ≤ ∑ k ∈ Finset.range (t + 1), (2 * ceEps ^ 2 * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ceEps ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ 2 * ceEps ^ 2 * ((1 + (t : ℝ)) ^ (-(1 / 6 : ℝ) + 1) / (-(1 / 6 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_add_one_rpow_le_of_neg (by norm_num) (by norm_num) t) (by positivity)
    _ = (12 / 5) * ceEps ^ 2 * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) := by
          rw [show -(1 / 6 : ℝ) + 1 = (5 / 6 : ℝ) by norm_num]; ring

private lemma termI4_ce_le (t : ℕ) :
    termI4 ceTrajMeasure ceLipLoss ceEps ceDelta ceEta ceLam ceTau t ≤
      ceEps * ceG ^ 2 * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) := by
  rw [termI4_def]
  have hterm (k : ℕ) :
      ceEta k * ∫ ω, ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau k ω‖ ^ 2 ∂ceTrajMeasure ≤
        (((1 : ℝ) * ceG) ^ 2 / (1 - ceLam) ^ 2) * (1 + (k : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    have hbd (ω : Π n, OuterX 1 Bool n) :
        ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau k ω‖ ^ 2 ≤
          (((1 : ℝ) * ceG / ceDelta k) / (1 - ceLam)) ^ 2 := by
      have hsum := norm_dfoEpochSum_le hasBoundedLoss_ceLipLoss (ceDelta_pos k) ceLam_pos.le
        ceLam_lt_one (ℓ := ceLipLoss) (η := ceEta) (τ := ceTau) ω
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hsum) 2
    have hint : Integrable
        (fun ω ↦ ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau k ω‖ ^ 2) ceTrajMeasure :=
      Integrable.of_bound
        (((dfoEpochSum_measurable (Z := Bool) hasBoundedLoss_ceLipLoss.measurable_uncurry
          ceDelta ceEta ceLam ceTau k).norm).pow_const 2).aestronglyMeasurable
        ((((1 : ℝ) * ceG / ceDelta k) / (1 - ceLam)) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd ω)
    have hint_le :
        ∫ ω, ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau k ω‖ ^ 2 ∂ceTrajMeasure ≤
          (((1 : ℝ) * ceG / ceDelta k) / (1 - ceLam)) ^ 2 := by
      refine (integral_mono hint (integrable_const _) hbd).trans_eq ?_
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hη := ceEta_pos k
    have hδ := ceDelta_pos k
    have h1m : 0 < 1 - ceLam := sub_pos.mpr ceLam_lt_one
    calc
      ceEta k * ∫ ω, ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau k ω‖ ^ 2 ∂ceTrajMeasure
          ≤ ceEta k * ((((1 : ℝ) * ceG / ceDelta k) / (1 - ceLam)) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le hη.le
      _ = (((1 : ℝ) * ceG) ^ 2 / (1 - ceLam) ^ 2) * (ceEta k / ceDelta k ^ 2) := by
            field_simp [hδ.ne', h1m.ne']
      _ = (((1 : ℝ) * ceG) ^ 2 / (1 - ceLam) ^ 2) * (1 + (k : ℝ)) ^ (-(1 / 3 : ℝ)) := by
            rw [ceEta_div_ceDelta_sq]
  have h1m_pos : 0 < 1 - ceLam := sub_pos.mpr ceLam_lt_one
  have h1m : 0 ≤ ceEps * (1 - ceLam) / 2 := by
    have hε := ceEps_pos
    positivity
  calc
    (ceEps * (1 - ceLam) / 2) *
        ∑ k ∈ Finset.range (t + 1),
          ceEta k * ∫ ω, ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau k ω‖ ^ 2 ∂ceTrajMeasure
        ≤ (ceEps * (1 - ceLam) / 2) *
            ∑ k ∈ Finset.range (t + 1),
              ((((1 : ℝ) * ceG) ^ 2 / (1 - ceLam) ^ 2) * (1 + (k : ℝ)) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) h1m
    _ = ((ceEps * (1 - ceLam) / 2) * (((1 : ℝ) * ceG) ^ 2 / (1 - ceLam) ^ 2)) *
          ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-(1 / 3 : ℝ)) := by
          rw [← Finset.mul_sum, mul_assoc]
    _ ≤ ((ceEps * (1 - ceLam) / 2) * (((1 : ℝ) * ceG) ^ 2 / (1 - ceLam) ^ 2)) *
          ((1 + (t : ℝ)) ^ (-(1 / 3 : ℝ) + 1) / (-(1 / 3 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_add_one_rpow_le_of_neg (by norm_num) (by norm_num) t) (by positivity)
    _ = ceEps * ceG ^ 2 * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [show -(1 / 3 : ℝ) + 1 = (2 / 3 : ℝ) by norm_num]
          have h1m_ne : 1 - ceLam ≠ 0 := h1m_pos.ne'
          field_simp [h1m_ne]
          rw [ceLam_def]; ring

private lemma exists_threshold_rpow_neg_lt {p C ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, C * (1 + (t : ℝ)) ^ (-p) < ε := by
  have htend : Tendsto (fun t : ℕ ↦ C * (1 + (t : ℝ)) ^ (-p)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul C
  exact eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))

/-- **Counterexample to Lemma C.2 and Lemma 4.2 without parameterwise loss Lipschitzness**: on
dimension `d = 1`
and binary sample space `Bool`, there exists a model `(ℓ, D, T)` satisfying Assumptions 3.1–3.5
(`IsSmoothPerfRisk`, `HasBoundedLoss`, `HasLipschitzDistMap`, `HasGeometricMixing`,
`HasSmoothKernel`) with `0 < ρ < 1` and `0 < lam < 1` (without `HasLipschitzLoss`), step-size
exponents `α = 2 / 3`, `β = 1 / 6`, `η₀ = 1`, `δ₀ = 1`, and mixing-adapted epoch lengths `τ`
such that for every threshold pair `(t₁, t₂)`, there exists `t ≥ max t₁ t₂` where `termI2`
strictly exceeds `constC2 L G L₁ L₂ η₀ δ₀ α β * (1 ^ 2 / (1 - lam) ^ 2) * √(avgGradNormSq) *
(1 + t) ^ (1 - (α - 2 * β))`. -/
theorem counterexample_lemmaC2_missing_lipschitzLoss :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure Bool)
      (T_ker : EuclideanSpace ℝ (Fin 1) → Kernel Bool Bool)
      (L G L₁ ρ M L₂ η₀ δ₀ α β lam : ℝ) (τ : ℕ → ℕ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : Bool)
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (_ : ∀ θ, IsMarkovKernel (T_ker θ))
      (hG : HasBoundedLoss ℓ G)
      (hT : HasSmoothKernel T_ker L₂),
      IsSmoothPerfRisk ℓ D L ∧
      HasLipschitzDistMap D L₁ ∧
      HasGeometricMixing T_ker D ρ M ∧
      0 < η₀ ∧ 0 < δ₀ ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 / 2 ∧
      0 < 2 * α - 4 * β ∧ 2 * α - 4 * β < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < lam ∧ lam < 1 ∧
      (∀ k, 1 ≤ τ k) ∧
      (∀ k : ℕ,
        (1 / Real.log (1 / max ρ lam)) * (Real.log (1 + (k : ℝ)) + max (Real.log (δ₀ / 1)) 0) ≤
          (τ k : ℝ)) ∧
      (let δ : ℕ → ℝ := fun k ↦ δ₀ * (1 + (k : ℝ)) ^ (-β)
       let η : ℕ → ℝ := fun k ↦ η₀ * (1 + (k : ℝ)) ^ (-α)
       let P := dfoTrajectoryMeasure hT ℓ hG.measurable_uncurry δ η lam τ θ₀ z₀
       ∀ t₁ t₂ : ℕ, ∃ t ≥ max t₁ t₂,
         constC2 L G L₁ L₂ η₀ δ₀ α β * ((1 : ℝ) ^ 2 / (1 - lam) ^ 2) *
             Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) * (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) <
           termI2 P ℓ D δ η lam τ t) := by
  refine ⟨ceLipLoss, ceLipDist, ceLipKernel, ceEps, ceG, 1, ceRho, 1, 0, 1, 1,
    2 / 3, 1 / 6, ceLam, ceTau, 0, false,
    instIsProbabilityMeasureCeLipDist, instIsMarkovKernelCeLipKernel,
    hasBoundedLoss_ceLipLoss, hasSmoothKernel_ceLipKernel,
    isSmoothPerfRisk_ceLipLoss, hasLipschitzDistMap_ceLipDist, hasGeometricMixing_ceLipKernel,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ceRho_pos, ceRho_lt_one, ceLam_pos, ceLam_lt_one,
    ceTau_ge_one, ceTau_log_lb, ?_⟩
  have hδ_eq : (fun k : ℕ ↦ (1 : ℝ) * (1 + (k : ℝ)) ^ (-(1 / 6 : ℝ))) = ceDelta := by
    ext k; rw [ceDelta_def, powerStepSize_apply]
  have hη_eq : (fun k : ℕ ↦ (1 : ℝ) * (1 + (k : ℝ)) ^ (-(2 / 3 : ℝ))) = ceEta := by
    ext k; rw [ceEta_def, powerStepSize_apply]
  dsimp only
  rw [hδ_eq, hη_eq]
  change ∀ t₁ t₂ : ℕ, ∃ t ≥ max t₁ t₂,
    constC2 ceEps ceG 1 0 1 1 (2 / 3) (1 / 6) * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) *
        Real.sqrt (avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t) *
        (1 + (t : ℝ)) ^ (1 - ((2 / 3 : ℝ) - 2 * (1 / 6))) <
      termI2 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t
  let c₂ : ℝ := constC2 ceEps ceG 1 0 1 1 (2 / 3) (1 / 6)
  have hc2_nn : 0 ≤ c₂ := by
    dsimp [c₂]; rw [constC2_apply]
    have h1 : 0 ≤ 1 * ceG ^ 2 + 0 * ceG ^ 2 + Real.sqrt ceEps * ceG ^ (3 / 2 : ℝ) := by
      have := ceEps_pos; have := ceG_pos; positivity
    have h2 : 0 ≤ Real.sqrt (1 - 2 * (2 / 3) + 4 * (1 / 6)) := Real.sqrt_nonneg _
    positivity
  let K₁ : ℝ := constC1 ceG 1 * (1 - ceLam) + ceEps * ceG ^ 2 +
    c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) * ceEps
  let K₂ : ℝ := (12 / 5) * ceEps ^ 2
  have hK1_nn : 0 ≤ K₁ := by
    have := constC1_pos ceG_pos zero_lt_one; have := sub_pos.mpr ceLam_lt_one
    have := ceEps_pos; have := ceG_pos; dsimp [K₁]; positivity
  have hK2_nn : 0 ≤ K₂ := by dsimp [K₂]; have := ceEps_pos; positivity
  obtain ⟨t_large, ht_large⟩ := exists_threshold_rpow_neg_lt (p := 1 / 6) (C := K₁ + K₂)
    (ε := ceEps ^ 2 / 8) (by norm_num) (by have := ceEps_pos; positivity)
  intro t₁ t₂
  refine ⟨max (max t₁ t₂) t_large, le_max_left _ _, ?_⟩
  let t : ℕ := max (max t₁ t₂) t_large
  have ht_ge : t_large ≤ t := le_max_right _ _
  have hx_ge1 : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hx_pos : (0 : ℝ) < 1 + (t : ℝ) := by linarith
  have hsqrt_le :
      Real.sqrt (avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t) ≤
        ceEps := by
    rw [← Real.sqrt_sq ceEps_pos.le]
    exact Real.sqrt_le_sqrt (avgGradNormSq_le t)
  have hrhs_le :
      c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) *
          Real.sqrt (avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t) *
          (1 + (t : ℝ)) ^ (1 - ((2 / 3 : ℝ) - 2 * (1 / 6))) ≤
        (c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) * ceEps) * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [show (1 : ℝ) - ((2 / 3 : ℝ) - 2 * (1 / 6)) = (2 / 3 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hc2_nn (by positivity))) (by positivity)
  have hdecomp :
      gradNormSqSum ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t ≤
        termI1 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
        termI2 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
        termI3 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
        termI4 ceTrajMeasure ceLipLoss ceEps ceDelta ceEta ceLam ceTau t := by
    rw [ceTrajMeasure_def]
    exact gradNormSqSum_le_sum_four_terms (Measure.dirac (0, false)) hasSmoothKernel_ceLipKernel
      isSmoothPerfRisk_ceLipLoss hasBoundedLoss_ceLipLoss
      (fun k _ ↦ ceEta_pos k) (fun k _ ↦ ceDelta_pos k) ceLam_lt_one
  have hI1 : termI1 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t ≤
      constC1 ceG 1 * (1 - ceLam) * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) :=
    termI1_le ceTrajMeasure hasBoundedLoss_ceLipLoss zero_lt_one (by norm_num) ceLam_lt_one.le t
  have hI3 := termI3_ce_le t
  have hI4 := termI4_ce_le t
  have hsum_bound :
      termI1 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
        termI3 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
        termI4 ceTrajMeasure ceLipLoss ceEps ceDelta ceEta ceLam ceTau t +
        c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) *
          Real.sqrt (avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t) *
          (1 + (t : ℝ)) ^ (1 - ((2 / 3 : ℝ) - 2 * (1 / 6))) <
        gradNormSqSum ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t := by
    have hsplit1 : (1 + (t : ℝ)) ^ (2 / 3 : ℝ) =
        (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      have h1 : (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 3 : ℝ)) =
          (1 + (t : ℝ)) ^ (1 : ℝ) * (1 + (t : ℝ)) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hx_pos]
      norm_num
    have hsplit2 : (1 + (t : ℝ)) ^ (5 / 6 : ℝ) =
        (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ)) := by
      have h1 : (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ)) =
          (1 + (t : ℝ)) ^ (1 : ℝ) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ)) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hx_pos]
      norm_num
    have hexp_le : (1 + (t : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    have hdom : K₁ * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) + K₂ * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) ≤
        (1 + (t : ℝ)) * ((K₁ + K₂) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) := by
      rw [hsplit1, hsplit2]
      have h1 : K₁ * ((1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 3 : ℝ))) ≤
          K₁ * ((1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hx_pos.le) hK1_nn
      linarith [show K₁ * ((1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) +
          K₂ * ((1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) =
          (1 + (t : ℝ)) * ((K₁ + K₂) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) by ring]
    have hlt_eps : (1 + (t : ℝ)) * ((K₁ + K₂) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) <
        (1 + (t : ℝ)) * (ceEps ^ 2 / 8) :=
      mul_lt_mul_of_pos_left (ht_large t ht_ge) hx_pos
    have hgsq := gradNormSqSum_ge t
    have hK1_eq : K₁ * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) =
        constC1 ceG 1 * (1 - ceLam) * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) +
        ceEps * ceG ^ 2 * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) +
        (c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) * ceEps) * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) := by
      dsimp [K₁]; ring
    have hK2_eq : K₂ * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) =
        (12 / 5) * ceEps ^ 2 * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) := rfl
    calc
      termI1 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
          termI3 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t +
          termI4 ceTrajMeasure ceLipLoss ceEps ceDelta ceEta ceLam ceTau t +
          c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) *
            Real.sqrt
              (avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t) *
            (1 + (t : ℝ)) ^ (1 - ((2 / 3 : ℝ) - 2 * (1 / 6)))
          ≤ constC1 ceG 1 * (1 - ceLam) * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) +
              (12 / 5) * ceEps ^ 2 * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) +
              ceEps * ceG ^ 2 * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) +
              (c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) * ceEps) * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) := by
            linarith
      _ = K₁ * (1 + (t : ℝ)) ^ (2 / 3 : ℝ) + K₂ * (1 + (t : ℝ)) ^ (5 / 6 : ℝ) := by
            rw [hK1_eq, hK2_eq]; ring
      _ ≤ (1 + (t : ℝ)) * ((K₁ + K₂) * (1 + (t : ℝ)) ^ (-(1 / 6 : ℝ))) := hdom
      _ < (1 + (t : ℝ)) * (ceEps ^ 2 / 8) := hlt_eps
      _ ≤ gradNormSqSum ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t := by
            linarith
  change
    c₂ * ((1 : ℝ) ^ 2 / (1 - ceLam) ^ 2) *
        Real.sqrt (avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t) *
        (1 + (t : ℝ)) ^ (1 - ((2 / 3 : ℝ) - 2 * (1 / 6))) <
      termI2 ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau t
  linarith

/-- **Counterexample to Theorem 3.1 without parameterwise loss Lipschitzness**:
on dimension `d = 1` and binary sample space `Bool`, there exists a model `(ℓ, D, T)` satisfying
Assumptions 3.1–3.5 (`IsSmoothPerfRisk`, `HasBoundedLoss`, `HasLipschitzDistMap`,
`HasGeometricMixing`, `HasSmoothKernel`) with `0 < ρ < 1` and `0 < lam < 1` (without
`HasLipschitzLoss`), step sizes `η_k = (1 + k) ^ (-2 / 3)`, query radii `δ_k = (1 + k) ^ (-1 / 6)`,
and mixing-adapted epoch lengths `τ_k = max 1 ⌈(2 / log(1 / max ρ lam)) * log(1 + k)⌉₊` such that
for every threshold `t₀ : ℕ`, there exists `T ≥ t₀` where `avgGradNormSq` strictly exceeds
`12 * forgetObj c₅ c₆ c₇ lam * 1 ^ (2 / 3) * (1 + T) ^ (-1 / 3)`. -/
theorem counterexample_thm1_missing_lipschitzLoss :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 1) → Bool → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure Bool)
      (T_ker : EuclideanSpace ℝ (Fin 1) → Kernel Bool Bool)
      (L G L₁ ρ M L₂ lam : ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (z₀ : Bool)
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (_ : ∀ θ, IsMarkovKernel (T_ker θ))
      (hG : HasBoundedLoss ℓ G)
      (hT : HasSmoothKernel T_ker L₂),
      IsSmoothPerfRisk ℓ D L ∧
      HasLipschitzDistMap D L₁ ∧
      HasGeometricMixing T_ker D ρ M ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < lam ∧ lam < 1 ∧
      (let δ : ℕ → ℝ := fun k ↦ (1 : ℝ) ^ (1 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-1 / 6 : ℝ)
       let η : ℕ → ℝ := fun k ↦ (1 : ℝ) ^ (-2 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-2 / 3 : ℝ)
       let τ : ℕ → ℕ :=
         fun k ↦ max 1 ⌈(2 / Real.log (1 / max ρ lam)) * Real.log (1 + (k : ℝ))⌉₊
       let c₅ : ℝ := 2 * G
       let c₆ : ℝ := max (L ^ 2) (G ^ 2 * (1 - 1 / 6)) / (1 - 2 * (1 / 6))
       let c₇ : ℝ := L * G ^ 2 / (2 * (1 / 6) - 2 / 3 + 1)
       let P := dfoTrajectoryMeasure hT ℓ hG.measurable_uncurry δ η lam τ θ₀ z₀
       ∀ t₀ : ℕ, ∃ T ≥ t₀,
         12 * forgetObj c₅ c₆ c₇ lam * (1 : ℝ) ^ (2 / 3 : ℝ) * (1 + (T : ℝ)) ^ (-(1 / 3 : ℝ)) <
           avgGradNormSq P ℓ D δ η lam τ T) := by
  refine ⟨ceLipLoss, ceLipDist, ceLipKernel, ceEps, ceG, 1, ceRho, 1, 0, ceLam, 0, false,
    instIsProbabilityMeasureCeLipDist, instIsMarkovKernelCeLipKernel,
    hasBoundedLoss_ceLipLoss, hasSmoothKernel_ceLipKernel,
    isSmoothPerfRisk_ceLipLoss, hasLipschitzDistMap_ceLipDist, hasGeometricMixing_ceLipKernel,
    ceRho_pos, ceRho_lt_one, ceLam_pos, ceLam_lt_one, ?_⟩
  have hδ_eq : (fun k : ℕ ↦ (1 : ℝ) ^ (1 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-1 / 6 : ℝ)) = ceDelta := by
    ext k
    rw [ceDelta_def, powerStepSize_apply]
    norm_num
  have hη_eq : (fun k : ℕ ↦ (1 : ℝ) ^ (-2 / 3 : ℝ) * (1 + (k : ℝ)) ^ (-2 / 3 : ℝ)) = ceEta := by
    ext k
    rw [ceEta_def, powerStepSize_apply]
    norm_num
  have hτ_eq : (fun k : ℕ ↦
      max 1 ⌈(2 / Real.log (1 / max ceRho ceLam)) * Real.log (1 + (k : ℝ))⌉₊) = ceTau := rfl
  dsimp only
  rw [hδ_eq, hη_eq, hτ_eq]
  let c₅ : ℝ := 2 * ceG
  let c₆ : ℝ := max (ceEps ^ 2) (ceG ^ 2 * (1 - 1 / 6)) / (1 - 2 * (1 / 6))
  let c₇ : ℝ := ceEps * ceG ^ 2 / (2 * (1 / 6) - 2 / 3 + 1)
  change ∀ t₀ : ℕ, ∃ T ≥ t₀,
    12 * forgetObj c₅ c₆ c₇ ceLam * (1 : ℝ) ^ (2 / 3 : ℝ) * (1 + (T : ℝ)) ^ (-(1 / 3 : ℝ)) <
      avgGradNormSq ceTrajMeasure ceLipLoss ceLipDist ceDelta ceEta ceLam ceTau T
  obtain ⟨t_large, ht_large⟩ := exists_threshold_rpow_neg_lt (p := 1 / 3)
    (C := 12 * forgetObj c₅ c₆ c₇ ceLam * (1 : ℝ) ^ (2 / 3 : ℝ))
    (ε := ceEps ^ 2 / 8) (by norm_num) (by have := ceEps_pos; positivity)
  intro t₀
  refine ⟨max t₀ t_large, le_max_left _ _, ?_⟩
  exact (ht_large (max t₀ t_large) (le_max_right _ _)).trans_le (avgGradNormSq_ge _)

end Papers.arxiv_2310_05792
