module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.System

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Information-State Representation of the Risk-Sensitive Cost

This module proves the equivalence `dmCost_eq_infoStateCost` (`\eqref{eq:cost information states}`)
between the DM's risk-sensitive cost $J(u)$ under $\mathcal{P}^u$ and the information-state cost
$\mathcal{J}(u)$ under $\mathcal{P}^\dagger$ unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_01134.dmCost_eq_infoStateCost`: equivalence $J(u) = \mathcal{J}(u)$ under
  absolute continuity $\phi(y) = 0 \implies \phi(y - h(x)) = 0$ and boundedness of $\phi$,
  $\exp(\mu L)$, and $\exp(\mu \Phi)$.

## Source correspondence

* Section III-A in `gaslighting.tex`:
  equations `\eqref{eq:cost}`–`\eqref{eq:cost information states}`.

## Formalization Notes

None for this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2304_01134

noncomputable section

private lemma infoStateSeq_truncate {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (y : Fin (K + 1) → ℝ) :
    ∀ k : ℕ, k ≤ K →
      infoStateSeq (truncateSystem sys) (truncateControl u) (Fin.init y) k =
        infoStateSeq sys u y k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_lt : k < K := hk
    have hk_lt' : k < K + 1 := Nat.lt_succ_of_lt hk_lt
    rw [infoStateSeq_succ_of_lt _ _ _ hk_lt, infoStateSeq_succ_of_lt _ _ _ hk_lt']
    rw [infoStateSeq_truncate sys u y k (Nat.le_of_lt hk_lt)]
    ext z
    simp only [infoStateUpdate_def, truncateSystem_ψ, truncateSystem_μ, truncateSystem_L,
      truncateSystem_φ, truncateSystem_h, truncateSystem_b, truncateControl_apply,
      obsPrefix_truncate, Fin.init, Fin.castSucc_mk]

private lemma lintegral_infoStateUpdate_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_nn : ∀ ξ, 0 ≤ σ ξ) (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume)
    {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, ENNReal.ofReal (infoStateUpdate sys u y σ z) * G z ∂volume =
      ∫⁻ ξ, ENNReal.ofReal (σ ξ) *
        (ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y) *
          ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) * G z ∂volume) ∂volume := by
  have hae := infoStateUpdate_ae_integrable sys hsys hφHat hl u y hσ_nn hσ_meas hσ_int
  have hcongr : (fun z ↦ ENNReal.ofReal (infoStateUpdate sys u y σ z) * G z) =ᵐ[volume]
      fun z ↦ (∫⁻ ξ, ENNReal.ofReal (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        likelihoodRatio sys.φ sys.h ξ y * σ ξ) ∂volume) * G z := by
    filter_upwards [hae] with z hz
    rw [infoStateUpdate_def, ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ fun ξ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hsys.2.2.1.nonneg _) (Real.exp_pos _).le)
        (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h _ _)) (hσ_nn ξ))]
  rw [lintegral_congr_ae hcongr]
  have hsplit : (fun z ↦ (∫⁻ ξ, ENNReal.ofReal (sys.ψ (z - sys.b ξ u) *
      Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y * σ ξ) ∂volume) * G z) =
      fun z ↦ ∫⁻ ξ, ENNReal.ofReal (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        likelihoodRatio sys.φ sys.h ξ y * σ ξ) * G z ∂volume := by
    ext z
    have hm_z : Measurable (fun ξ ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u) *
        Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y * σ ξ)) :=
      ((measurable_infoStateIntegrand sys hsys u y hσ_meas).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [← lintegral_mul_const _ hm_z]
  rw [hsplit]
  have hm_prod : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
        likelihoodRatio sys.φ sys.h p.2 y * σ p.2) * G p.1)
      (volume.prod volume) :=
    ((measurable_infoStateIntegrand sys hsys u y hσ_meas).ennreal_ofReal.mul
      (hG.comp measurable_fst)).aemeasurable
  rw [lintegral_lintegral_swap hm_prod]
  refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hfac : (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
      likelihoodRatio sys.φ sys.h ξ y * σ ξ) * G z) =
      fun z ↦ (ENNReal.ofReal (σ ξ) *
        ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y)) *
        (ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) * G z) := by
    ext z
    have hmul : sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        likelihoodRatio sys.φ sys.h ξ y * σ ξ =
        (σ ξ * (Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y)) *
          sys.ψ (z - sys.b ξ u) := by ring
    rw [hmul, ENNReal.ofReal_mul (mul_nonneg (hσ_nn ξ)
      (mul_nonneg (Real.exp_pos _).le (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h _ _))),
      ENNReal.ofReal_mul (hσ_nn ξ), mul_assoc]
  simp_rw [hfac]
  have hm_psiG : Measurable (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) * G z) :=
    (hsys.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal.mul hG
  rw [lintegral_const_mul _ hm_psiG]
  simp_rw [mul_assoc]

private lemma lintegral_stateTraj_eq_infoStateSeq :
    ∀ {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K),
      IsControlSystem sys → (∀ k, Measurable (u k)) →
      ∀ {φHat l : ℝ}, (∀ v, sys.φ v ≤ φHat) →
      (∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) →
      ∀ (y : Fin K → ℝ) {G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}, Measurable G →
      ∫⁻ p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)),
        (∏ i : Fin K, ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj sys u (p.1, p.2, y) i.castSucc) (u i (obsPrefix y i))) *
          likelihoodRatio sys.φ sys.h (stateTraj sys u (p.1, p.2, y) i.castSucc) (y i))) *
          G (stateTraj sys u (p.1, p.2, y) (Fin.last K))
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)).prod
          (Measure.pi fun _ : Fin K ↦ volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w))) =
      ∫⁻ z, ENNReal.ofReal (infoStateSeq sys u y K z) * G z ∂volume
  | _, _, 0, sys, u, hsys, _, _, _, _, _, y, G, hG => by
    have hρ := hsys.2.1
    have hψ := hsys.2.2.1
    have := hρ.isProbabilityMeasure_withDensity
    have := hψ.isProbabilityMeasure_withDensity
    let ρM := volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)
    let ψM := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
    have hm : AEMeasurable (fun p : EuclideanSpace ℝ (Fin _) ×
        (Fin 0 → EuclideanSpace ℝ (Fin _)) ↦ G p.1) (ρM.prod (Measure.pi fun _ ↦ ψM)) :=
      (hG.comp measurable_fst).aemeasurable
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, stateTraj_zero, Fin.last_zero,
      infoStateSeq_zero]
    rw [lintegral_prod _ hm]
    dsimp only
    simp_rw [lintegral_const, measure_univ, mul_one]
    rw [lintegral_withDensity_eq_lintegral_mul volume hρ.measurable.ennreal_ofReal hG]
    simp [Pi.mul_apply]
  | n, m, K + 1, sys, u, hsys, hu, φHat, l, hφHat, hl, y, G, hG => by
    have hρ := hsys.2.1
    have hψ := hsys.2.2.1
    have := hρ.isProbabilityMeasure_withDensity
    have := hψ.isProbabilityMeasure_withDensity
    let ρM := volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)
    let ψM := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
    have htrunc_seq := infoStateSeq_truncate sys u y K le_rfl
    rw [infoStateSeq_succ_of_lt sys u y (Nat.lt_succ_self K), ← htrunc_seq]
    have hσK := infoStateSeq_integrable (truncateSystem sys) (truncateControl u)
      (isControlSystem_truncate hsys) hφHat hl (Fin.init y) K
    have hσK_nn := infoStateSeq_nonneg (truncateSystem sys) (truncateControl u)
      hρ.nonneg hψ.nonneg hsys.2.2.2.1.nonneg (Fin.init y) K
    have hy_last : y ⟨K, Nat.lt_succ_self K⟩ = y (Fin.last K) := rfl
    have hu_last : u ⟨K, Nat.lt_succ_self K⟩ (obsPrefix y ⟨K, Nat.lt_succ_self K⟩) =
        u (Fin.last K) (obsPrefix y (Fin.last K)) := rfl
    rw [lintegral_infoStateUpdate_mul sys hsys hφHat hl _ _ hσK_nn hσK.2 hσK.1 hG]
    simp_rw [hy_last, hu_last]
    let G' : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun ξ ↦
      ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ (u (Fin.last K) (obsPrefix y (Fin.last K)))) *
        likelihoodRatio sys.φ sys.h ξ (y (Fin.last K))) *
      ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ (u (Fin.last K) (obsPrefix y (Fin.last K))))) *
        G z ∂volume
    have hG' : Measurable G' := by
      have hm1 : Measurable (fun ξ ↦ ENNReal.ofReal (Real.exp (sys.μ *
          sys.L ξ (u (Fin.last K) (obsPrefix y (Fin.last K)))) *
          likelihoodRatio sys.φ sys.h ξ (y (Fin.last K)))) :=
        ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_id.prodMk measurable_const))).exp.mul
          ((hsys.2.2.2.1.measurable.comp (measurable_const.sub
            hsys.2.2.2.2.2.2.1)).div_const _)).ennreal_ofReal
      have hm2 : Measurable (fun ξ ↦ ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ (u (Fin.last K)
          (obsPrefix y (Fin.last K))))) * G z ∂volume) := by
        have hm_j : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (sys.ψ (q.2 - sys.b q.1 (u (Fin.last K) (obsPrefix y (Fin.last K))))) *
              G q.2) :=
          ((hψ.measurable.comp (measurable_snd.sub (hsys.2.2.2.2.2.1.comp
            (measurable_fst.prodMk measurable_const)))).ennreal_ofReal).mul
            (hG.comp measurable_snd)
        exact hm_j.lintegral_prod_right'
      exact hm1.mul hm2
    have ih := lintegral_stateTraj_eq_infoStateSeq (truncateSystem sys) (truncateControl u)
      (isControlSystem_truncate hsys) (fun k ↦ hu k.castSucc) hφHat hl (Fin.init y) hG'
    rw [← ih]
    have hm_outer : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ↦
        (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj sys u (p.1, p.2, y) i.castSucc) (u i (obsPrefix y i))) *
          likelihoodRatio sys.φ sys.h (stateTraj sys u (p.1, p.2, y) i.castSucc) (y i))) *
          G (stateTraj sys u (p.1, p.2, y) (Fin.last (K + 1))))
        (ρM.prod (Measure.pi fun _ ↦ ψM)) := by
      have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ↦
          ∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
            (stateTraj sys u (p.1, p.2, y) i.castSucc) (u i (obsPrefix y i))) *
            likelihoodRatio sys.φ sys.h (stateTraj sys u (p.1, p.2, y) i.castSucc) (y i))) := by
        refine Finset.measurable_prod _ fun i _ ↦ ?_
        have hconst : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ↦ y) := measurable_const
        have hx := (measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu i.castSucc).comp
          (measurable_fst.prodMk (measurable_snd.prodMk hconst))
        exact (((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (hx.prodMk measurable_const))).exp).mul ((hsys.2.2.2.1.measurable.comp
            (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp hx))).div_const _)).ennreal_ofReal
      have hconstK : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ↦ y) := measurable_const
      have hxK := (measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu (Fin.last (K + 1))).comp
        (measurable_fst.prodMk (measurable_snd.prodMk hconstK))
      exact (hm_p.mul (hG.comp hxK)).aemeasurable
    rw [lintegral_prod _ hm_outer]
    have hm_ih : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin K → EuclideanSpace ℝ (Fin n)) ↦
        (∏ i : Fin K, ENNReal.ofReal (Real.exp ((truncateSystem sys).μ * (truncateSystem sys).L
          (stateTraj (truncateSystem sys) (truncateControl u) (p.1, p.2, Fin.init y) i.castSucc)
          (truncateControl u i (obsPrefix (Fin.init y) i))) *
          likelihoodRatio (truncateSystem sys).φ (truncateSystem sys).h
            (stateTraj (truncateSystem sys) (truncateControl u) (p.1, p.2, Fin.init y) i.castSucc)
            (Fin.init y i))) *
          G' (stateTraj (truncateSystem sys) (truncateControl u)
            (p.1, p.2, Fin.init y) (Fin.last K)))
        (ρM.prod (Measure.pi fun _ ↦ ψM)) := by
      have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin K → EuclideanSpace ℝ (Fin n)) ↦
          ∏ i : Fin K, ENNReal.ofReal (Real.exp ((truncateSystem sys).μ * (truncateSystem sys).L
            (stateTraj (truncateSystem sys) (truncateControl u) (p.1, p.2, Fin.init y) i.castSucc)
            (truncateControl u i (obsPrefix (Fin.init y) i))) *
            likelihoodRatio (truncateSystem sys).φ (truncateSystem sys).h
              (stateTraj (truncateSystem sys) (truncateControl u)
                (p.1, p.2, Fin.init y) i.castSucc)
              (Fin.init y i))) := by
        refine Finset.measurable_prod _ fun i _ ↦ ?_
        have hconst : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦ Fin.init y) := measurable_const
        have hx := (measurable_stateTraj (truncateSystem sys) (truncateControl u)
          hsys.2.2.2.2.2.1 (fun k ↦ hu k.castSucc) i.castSucc).comp
          (measurable_fst.prodMk (measurable_snd.prodMk hconst))
        exact (((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (hx.prodMk measurable_const))).exp).mul ((hsys.2.2.2.1.measurable.comp
            (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp hx))).div_const _)).ennreal_ofReal
      have hconstK : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
          (Fin K → EuclideanSpace ℝ (Fin n)) ↦ Fin.init y) := measurable_const
      have hxK := (measurable_stateTraj (truncateSystem sys) (truncateControl u)
        hsys.2.2.2.2.2.1 (fun k ↦ hu k.castSucc) (Fin.last K)).comp
        (measurable_fst.prodMk (measurable_snd.prodMk hconstK))
      exact (hm_p.mul (hG'.comp hxK)).aemeasurable
    change _ = ∫⁻ p, _ ∂(ρM.prod (Measure.pi fun _ ↦ ψM))
    rw [lintegral_prod _ hm_ih]
    dsimp only
    refine lintegral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    dsimp only
    let e_w := (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ EuclideanSpace ℝ (Fin n)) (Fin.last K)).symm
    have mp_w : MeasurePreserving e_w (ψM.prod (Measure.pi fun _ ↦ ψM))
        (Measure.pi fun _ : Fin (K + 1) ↦ ψM) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ ψM) (Fin.last K)).symm
    rw [← mp_w.lintegral_comp_emb e_w.measurableEmbedding]
    have hsnoc_w : ∀ p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)),
        e_w p = Fin.snoc p.2 p.1 := fun p ↦ by
      ext j
      simp [e_w, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hcomp_w : (fun p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) ↦
        (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj sys u (x₀, e_w p, y) i.castSucc) (u i (obsPrefix y i))) *
          likelihoodRatio sys.φ sys.h (stateTraj sys u (x₀, e_w p, y) i.castSucc) (y i))) *
          G (stateTraj sys u (x₀, e_w p, y) (Fin.last (K + 1)))) =
        fun p ↦ (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj sys u (x₀, Fin.snoc p.2 p.1, y) i.castSucc) (u i (obsPrefix y i))) *
          likelihoodRatio sys.φ sys.h (stateTraj sys u (x₀, Fin.snoc p.2 p.1, y) i.castSucc)
            (y i))) *
          G (stateTraj sys u (x₀, Fin.snoc p.2 p.1, y) (Fin.last (K + 1))) := by
      ext p
      rw [hsnoc_w p]
    change ∫⁻ p, (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
        (stateTraj sys u (x₀, e_w p, y) i.castSucc) (u i (obsPrefix y i))) *
        likelihoodRatio sys.φ sys.h (stateTraj sys u (x₀, e_w p, y) i.castSucc) (y i))) *
        G (stateTraj sys u (x₀, e_w p, y) (Fin.last (K + 1)))
        ∂(ψM.prod (Measure.pi fun _ ↦ ψM)) = _
    rw [hcomp_w]
    have hm_split : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin K → EuclideanSpace ℝ (Fin n)) ↦
        (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj sys u (x₀, Fin.snoc p.2 p.1, y) i.castSucc) (u i (obsPrefix y i))) *
          likelihoodRatio sys.φ sys.h (stateTraj sys u (x₀, Fin.snoc p.2 p.1, y) i.castSucc)
            (y i))) *
          G (stateTraj sys u (x₀, Fin.snoc p.2 p.1, y) (Fin.last (K + 1))))
        (ψM.prod (Measure.pi fun _ ↦ ψM)) := by
      have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin K → EuclideanSpace ℝ (Fin n)) ↦
          ∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
            (stateTraj sys u (x₀, e_w p, y) i.castSucc) (u i (obsPrefix y i))) *
            likelihoodRatio sys.φ sys.h (stateTraj sys u (x₀, e_w p, y) i.castSucc)
              (y i))) := by
        refine Finset.measurable_prod _ fun i _ ↦ ?_
        have hconst : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦ y) := measurable_const
        have hx₀ : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦ x₀) := measurable_const
        have hx := (measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu i.castSucc).comp
          (hx₀.prodMk (e_w.measurable.prodMk hconst))
        exact (((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (hx.prodMk measurable_const))).exp).mul ((hsys.2.2.2.1.measurable.comp
            (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp hx))).div_const _)).ennreal_ofReal
      have hconstK : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
          (Fin K → EuclideanSpace ℝ (Fin n)) ↦ y) := measurable_const
      have hx₀K : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
          (Fin K → EuclideanSpace ℝ (Fin n)) ↦ x₀) := measurable_const
      have hxK := (measurable_stateTraj sys u hsys.2.2.2.2.2.1 hu (Fin.last (K + 1))).comp
        (hx₀K.prodMk (e_w.measurable.prodMk hconstK))
      have hm_ew : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦
          (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
            (stateTraj sys u (x₀, e_w p, y) i.castSucc) (u i (obsPrefix y i))) *
            likelihoodRatio sys.φ sys.h (stateTraj sys u (x₀, e_w p, y) i.castSucc) (y i))) *
            G (stateTraj sys u (x₀, e_w p, y) (Fin.last (K + 1))))
          (ψM.prod (Measure.pi fun _ ↦ ψM)) :=
        (hm_p.mul (hG.comp hxK)).aemeasurable
      simpa [hsnoc_w] using hm_ew
    rw [lintegral_prod_symm _ hm_split]
    dsimp only
    refine lintegral_congr_ae (ae_of_all _ fun w' ↦ ?_)
    have hprod_eq : ∀ w_last : EuclideanSpace ℝ (Fin n),
        (∏ i : Fin (K + 1), ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj sys u (x₀, Fin.snoc w' w_last, y) i.castSucc) (u i (obsPrefix y i))) *
          likelihoodRatio sys.φ sys.h
            (stateTraj sys u (x₀, Fin.snoc w' w_last, y) i.castSucc) (y i))) *
          G (stateTraj sys u (x₀, Fin.snoc w' w_last, y) (Fin.last (K + 1))) =
        (∏ i : Fin K, ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) i.castSucc)
          (truncateControl u i (obsPrefix (Fin.init y) i))) *
          likelihoodRatio sys.φ sys.h
            (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) i.castSucc)
            (Fin.init y i))) *
        (ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
          (u (Fin.last K) (obsPrefix y (Fin.last K)))) *
          likelihoodRatio sys.φ sys.h
            (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
            (y (Fin.last K))) *
          G (sys.b (stateTraj (truncateSystem sys) (truncateControl u)
            (x₀, w', Fin.init y) (Fin.last K)) (u (Fin.last K) (obsPrefix y (Fin.last K))) +
            w_last)) := by
      intro w_last
      rw [Fin.prod_univ_castSucc]
      have hsucc : stateTraj sys u (x₀, Fin.snoc w' w_last, y) (Fin.last (K + 1)) =
          sys.b (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y)
            (Fin.last K)) (u (Fin.last K) (obsPrefix y (Fin.last K))) + w_last := by
        have h1 := stateTraj_succ sys u (x₀, Fin.snoc w' w_last, y) (Fin.last K)
        have h2 := stateTraj_truncate sys u x₀ (Fin.snoc w' w_last) y (Fin.last K)
        have hsucc_last : (Fin.last K).succ = Fin.last (K + 1) := rfl
        simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
        rw [hsucc_last] at h1
        rw [h1, h2]
      have hlast_st : stateTraj sys u (x₀, Fin.snoc w' w_last, y) (Fin.last K).castSucc =
          stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K) := by
        simpa [Fin.init_snoc] using
          (stateTraj_truncate sys u x₀ (Fin.snoc w' w_last) y (Fin.last K)).symm
      rw [hsucc, hlast_st, mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := stateTraj_truncate sys u x₀ (Fin.snoc w' w_last) y i.castSucc
      simp only [Fin.init_snoc] at hi
      rw [← hi, truncateControl_apply, obsPrefix_truncate]
      rfl
    simp_rw [hprod_eq]
    have hm_shift_g : Measurable (fun w_last : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
          (u (Fin.last K) (obsPrefix y (Fin.last K)))) *
          likelihoodRatio sys.φ sys.h
            (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
            (y (Fin.last K))) *
          G (sys.b (stateTraj (truncateSystem sys) (truncateControl u)
            (x₀, w', Fin.init y) (Fin.last K)) (u (Fin.last K) (obsPrefix y (Fin.last K))) +
            w_last)) :=
      measurable_const.mul (hG.comp (measurable_const.add measurable_id))
    rw [lintegral_const_mul _ hm_shift_g]
    have hshift_w : ∫⁻ w_last, ENNReal.ofReal (Real.exp (sys.μ * sys.L
          (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
          (u (Fin.last K) (obsPrefix y (Fin.last K)))) *
          likelihoodRatio sys.φ sys.h
            (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
            (y (Fin.last K))) *
          G (sys.b (stateTraj (truncateSystem sys) (truncateControl u)
            (x₀, w', Fin.init y) (Fin.last K)) (u (Fin.last K) (obsPrefix y (Fin.last K))) +
            w_last) ∂ψM =
        G' (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y)
          (Fin.last K)) := by
      have hm_g : Measurable (fun w_last ↦
          G (sys.b (stateTraj (truncateSystem sys) (truncateControl u)
            (x₀, w', Fin.init y) (Fin.last K)) (u (Fin.last K) (obsPrefix y (Fin.last K))) +
            w_last)) := hG.comp (measurable_const.add measurable_id)
      rw [lintegral_const_mul _ hm_g]
      congr 1
      rw [lintegral_withDensity_eq_lintegral_mul volume hψ.measurable.ennreal_ofReal hm_g]
      have hsh := lintegral_add_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (sys.ψ (z - sys.b
          (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y) (Fin.last K))
          (u (Fin.last K) (obsPrefix y (Fin.last K))))) * G z)
        (sys.b (stateTraj (truncateSystem sys) (truncateControl u) (x₀, w', Fin.init y)
          (Fin.last K)) (u (Fin.last K) (obsPrefix y (Fin.last K))))
      dsimp only [Pi.mul_apply]
      simpa [sub_eq_add_neg, add_comm, add_sub_cancel_right] using hsh
    simp only [truncateSystem_μ, truncateSystem_L, truncateSystem_φ,
      truncateSystem_h]
    rw [hshift_w]

private lemma measurable_uncurry_infoStateSeq {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k)) :
    ∀ k : ℕ, Measurable (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      infoStateSeq sys u p.1 k p.2)
  | 0 => hsys.2.1.measurable.comp measurable_snd
  | k + 1 => by
    have ih := measurable_uncurry_infoStateSeq sys u hsys hu k
    by_cases hk : k < K
    · simp_rw [infoStateSeq_succ_of_lt _ _ _ hk]
      have hjoint : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦
          sys.ψ (q.1.2 - sys.b q.2 (u ⟨k, hk⟩ (obsPrefix q.1.1 ⟨k, hk⟩))) *
            Real.exp (sys.μ * sys.L q.2 (u ⟨k, hk⟩ (obsPrefix q.1.1 ⟨k, hk⟩))) *
            likelihoodRatio sys.φ sys.h q.2 (q.1.1 ⟨k, hk⟩) * infoStateSeq sys u q.1.1 k q.2) := by
        have huq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ u ⟨k, hk⟩ (obsPrefix q.1.1 ⟨k, hk⟩)) :=
          (hu ⟨k, hk⟩).comp
            ((measurable_obsPrefix ⟨k, hk⟩).comp (measurable_fst.comp measurable_fst))
        have hψq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦
            sys.ψ (q.1.2 - sys.b q.2 (u ⟨k, hk⟩ (obsPrefix q.1.1 ⟨k, hk⟩)))) :=
          hsys.2.2.1.measurable.comp ((measurable_snd.comp measurable_fst).sub
            (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk huq)))
        have hLq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦
            Real.exp (sys.μ * sys.L q.2 (u ⟨k, hk⟩ (obsPrefix q.1.1 ⟨k, hk⟩)))) :=
          (measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp (measurable_snd.prodMk huq))).exp
        have hyq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ q.1.1 ⟨k, hk⟩) :=
          (measurable_pi_apply (⟨k, hk⟩ : Fin K)).comp (measurable_fst.comp measurable_fst)
        have hlrq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
            EuclideanSpace ℝ (Fin n) ↦ likelihoodRatio sys.φ sys.h q.2 (q.1.1 ⟨k, hk⟩)) :=
          (hsys.2.2.2.1.measurable.comp (hyq.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div
            (hsys.2.2.2.1.measurable.comp hyq)
        exact ((hψq.mul hLq).mul hlrq).mul
          (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
    · simp_rw [infoStateSeq_of_ge _ _ _ (not_lt.mp hk)]
      exact ih

/-- **Information-state representation**: $J(u) = \mathcal{J}(u)$ when $\phi$ satisfies
$\phi(y)=0 \implies \phi(y-h(x))=0$, and $\phi$, $\exp(\mu L)$, $\exp(\mu\Phi)$ are bounded
above. -/
theorem dmCost_eq_infoStateCost {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k))
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0)
    {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ) :
    dmCost sys u = infoStateCost sys u := by
  rw [dmCost_eq_dmCostRef sys u hsys hu]
  have hρ := hsys.2.1
  have hψ := hsys.2.2.1
  have hφ := hsys.2.2.2.1
  have := hρ.isProbabilityMeasure_withDensity
  have := hψ.isProbabilityMeasure_withDensity
  have := hφ.isProbabilityMeasure_withDensity
  have := isProbabilityMeasure_refMeasure sys hρ hψ hφ
  let ρM := volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)
  let ψM := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
  let φM := volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)
  have hintegrand_eq : ∀ ω : ControlSpace n K,
      radonNikodymFactor sys u ω K * Real.exp (sys.μ * totalPathCost sys u ω) =
        (∏ i : Fin K, Real.exp (sys.μ * sys.L (stateTraj sys u ω i.castSucc)
            (u i (obsPrefix ω.2.2 i))) *
          likelihoodRatio sys.φ sys.h (stateTraj sys u ω i.castSucc) (ω.2.2 i)) *
        Real.exp (sys.μ * sys.Φ (stateTraj sys u ω (Fin.last K))) := by
    intro ω
    simp only [radonNikodymFactor_def, totalPathCost_def, Fin.isLt, ↓reduceIte, mul_add,
      Finset.mul_sum, Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]
    ring
  have hnn_ref : ∀ ω, 0 ≤ radonNikodymFactor sys u ω K *
      Real.exp (sys.μ * totalPathCost sys u ω) := fun ω ↦
    mul_nonneg (radonNikodymFactor_nonneg sys u hφ.nonneg ω K) (Real.exp_pos _).le
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
  have hle_dom : ∀ ω, radonNikodymFactor sys u ω K * Real.exp (sys.μ * totalPathCost sys u ω) ≤
      l ^ K * eΦ * radonNikodymFactor sys u ω K := by
    intro ω
    have hexp : Real.exp (sys.μ * totalPathCost sys u ω) ≤ l ^ K * eΦ := by
      simp only [totalPathCost_def, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum]
      refine mul_le_mul ?_ (heΦ _) (Real.exp_pos _).le (pow_nonneg hl_nn K)
      calc
        ∏ i : Fin K, Real.exp (sys.μ * sys.L (stateTraj sys u ω i.castSucc)
            (u i (obsPrefix ω.2.2 i)))
          ≤ ∏ _i : Fin K, l := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
              fun i _ ↦ hl _ _
        _ = l ^ K := by simp
    calc
      radonNikodymFactor sys u ω K * Real.exp (sys.μ * totalPathCost sys u ω)
        ≤ radonNikodymFactor sys u ω K * (l ^ K * eΦ) :=
          mul_le_mul_of_nonneg_left hexp (radonNikodymFactor_nonneg sys u hφ.nonneg ω K)
      _ = l ^ K * eΦ * radonNikodymFactor sys u ω K := mul_comm _ _
  have hmZ := measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
    hφ.measurable hu K
  have hZ_lt : ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K) ∂(refMeasure sys) < ⊤ := by
    rw [lintegral_radonNikodymFactor_eq_one sys u hsys hu hφ_abs]
    exact ENNReal.one_lt_top
  have hm_cost : Measurable (fun ω ↦ radonNikodymFactor sys u ω K *
      Real.exp (sys.μ * totalPathCost sys u ω)) :=
    hmZ.mul (measurable_const.mul (measurable_totalPathCost sys u hsys.2.2.2.2.2.1
      hsys.2.2.2.2.2.2.2.1 hsys.2.2.2.2.2.2.2.2 hu)).exp
  have hlt_cost : ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K *
      Real.exp (sys.μ * totalPathCost sys u ω)) ∂(refMeasure sys) < ⊤ := by
    calc
      ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K *
          Real.exp (sys.μ * totalPathCost sys u ω)) ∂(refMeasure sys)
        ≤ ∫⁻ ω, ENNReal.ofReal (l ^ K * eΦ) *
            ENNReal.ofReal (radonNikodymFactor sys u ω K) ∂(refMeasure sys) := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hl_nn K) heΦ_nn)]
          exact ENNReal.ofReal_le_ofReal (hle_dom ω)
      _ = ENNReal.ofReal (l ^ K * eΦ) *
            ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K) ∂(refMeasure sys) :=
          lintegral_const_mul _ hmZ.ennreal_ofReal
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ_lt
  have hint_cost : Integrable (fun ω ↦ radonNikodymFactor sys u ω K *
      Real.exp (sys.μ * totalPathCost sys u ω)) (refMeasure sys) := by
    refine ⟨hm_cost.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * totalPathCost sys u ω)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω K *
          Real.exp (sys.μ * totalPathCost sys u ω)) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_ref ω)]
    rwa [heq]
  have hlin_cost : ENNReal.ofReal (dmCostRef sys u) =
      ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * totalPathCost sys u ω)) ∂(refMeasure sys) :=
    ofReal_integral_eq_lintegral_ofReal hint_cost (ae_of_all _ hnn_ref)
  have hm_info_y : Measurable (fun y : Fin K → ℝ ↦
      ∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z)) := by
    have hm_j : Measurable (fun q : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        infoStateSeq sys u q.1 K q.2 * Real.exp (sys.μ * sys.Φ q.2)) :=
      (measurable_uncurry_infoStateSeq sys u hsys hu K).mul
        ((measurable_const.mul (hsys.2.2.2.2.2.2.2.2.comp measurable_snd)).exp)
    exact hm_j.stronglyMeasurable.integral_prod_right'.measurable
  have hnn_info : ∀ y, 0 ≤ ∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z) :=
    fun y ↦ integral_nonneg fun z ↦
      mul_nonneg (infoStateSeq_nonneg sys u hρ.nonneg hψ.nonneg hφ.nonneg y K z)
        (Real.exp_pos _).le
  have hlin_eq : ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * totalPathCost sys u ω)) ∂(refMeasure sys) =
      ∫⁻ ω, ENNReal.ofReal (∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
        ∂(refMeasure sys) := by
    have hleft : ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K *
        Real.exp (sys.μ * totalPathCost sys u ω)) ∂(refMeasure sys) =
        ∫⁻ y : Fin K → ℝ,
          ∫⁻ p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)),
            (∏ i : Fin K, ENNReal.ofReal (Real.exp (sys.μ * sys.L
              (stateTraj sys u (p.1, p.2, y) i.castSucc) (u i (obsPrefix y i))) *
              likelihoodRatio sys.φ sys.h (stateTraj sys u (p.1, p.2, y) i.castSucc) (y i))) *
              ENNReal.ofReal (Real.exp (sys.μ * sys.Φ (stateTraj sys u (p.1, p.2, y) (Fin.last K))))
          ∂(ρM.prod (Measure.pi fun _ ↦ ψM))
        ∂(Measure.pi fun _ ↦ φM) := by
      have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω K *
          Real.exp (sys.μ * totalPathCost sys u ω)))
          (ρM.prod ((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM))) :=
        hm_cost.ennreal_ofReal.aemeasurable
      rw [refMeasure_def, lintegral_prod _ hm1]
      have hswap_inner : ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ∫⁻ q : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ),
            ENNReal.ofReal (radonNikodymFactor sys u (x₀, q.1, q.2) K *
              Real.exp (sys.μ * totalPathCost sys u (x₀, q.1, q.2)))
            ∂((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) =
          ∫⁻ y : Fin K → ℝ, ∫⁻ w : Fin K → EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (radonNikodymFactor sys u (x₀, w, y) K *
              Real.exp (sys.μ * totalPathCost sys u (x₀, w, y)))
            ∂(Measure.pi fun _ ↦ ψM) ∂(Measure.pi fun _ ↦ φM) := fun x₀ ↦ by
        have hm2 : AEMeasurable (fun q : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
            ENNReal.ofReal (radonNikodymFactor sys u (x₀, q.1, q.2) K *
              Real.exp (sys.μ * totalPathCost sys u (x₀, q.1, q.2))))
            ((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) :=
          (hm_cost.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
        exact lintegral_prod_symm _ hm2
      simp_rw [hswap_inner]
      have hm_outer : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin K → ℝ) ↦
          ∫⁻ w : Fin K → EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (radonNikodymFactor sys u (p.1, w, p.2) K *
              Real.exp (sys.μ * totalPathCost sys u (p.1, w, p.2)))
            ∂(Measure.pi fun _ ↦ ψM))
          (ρM.prod (Measure.pi fun _ ↦ φM)) := by
        have hm_j : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × (Fin K → ℝ)) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦
            ENNReal.ofReal (radonNikodymFactor sys u (q.1.1, q.2, q.1.2) K *
              Real.exp (sys.μ * totalPathCost sys u (q.1.1, q.2, q.1.2)))) :=
          (hm_cost.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).ennreal_ofReal
        exact hm_j.lintegral_prod_right'.aemeasurable
      rw [← lintegral_prod _ hm_outer, lintegral_prod_symm _ hm_outer]
      dsimp only
      refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hm_pw : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin K → EuclideanSpace ℝ (Fin n)) ↦
          ENNReal.ofReal (radonNikodymFactor sys u (p.1, p.2, y) K *
            Real.exp (sys.μ * totalPathCost sys u (p.1, p.2, y))))
          (ρM.prod (Measure.pi fun _ ↦ ψM)) :=
        (hm_cost.comp (measurable_fst.prodMk (measurable_snd.prodMk
          (measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin n) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦ y))))).ennreal_ofReal.aemeasurable
      rw [← lintegral_prod _ hm_pw]
      refine lintegral_congr_ae (ae_of_all _ fun p ↦ ?_)
      change ENNReal.ofReal (radonNikodymFactor sys u (p.1, p.2, y) K *
        Real.exp (sys.μ * totalPathCost sys u (p.1, p.2, y))) = _
      rw [hintegrand_eq (p.1, p.2, y), ENNReal.ofReal_mul]
      · congr 1
        dsimp only
        induction (Finset.univ : Finset (Fin K)) using Finset.induction with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul
            (mul_nonneg (Real.exp_pos _).le (likelihoodRatio_nonneg hφ.nonneg sys.h _ _)), ihs]
      · exact Finset.prod_nonneg fun i _ ↦
          mul_nonneg (Real.exp_pos _).le (likelihoodRatio_nonneg hφ.nonneg sys.h _ _)
    have hright : ∫⁻ ω, ENNReal.ofReal (∫ z, infoStateSeq sys u ω.2.2 K z *
          Real.exp (sys.μ * sys.Φ z)) ∂(refMeasure sys) =
        ∫⁻ y : Fin K → ℝ, ∫⁻ z, ENNReal.ofReal (infoStateSeq sys u y K z) *
          ENNReal.ofReal (Real.exp (sys.μ * sys.Φ z)) ∂volume ∂(Measure.pi fun _ ↦ φM) := by
      have hm_in : ∀ y, Integrable (fun z ↦ infoStateSeq sys u y K z *
          Real.exp (sys.μ * sys.Φ z)) volume := fun y ↦ by
        have hb := (infoStateSeq_integrable sys u hsys hφHat hl y K).1.bdd_mul
          (hsys.2.2.2.2.2.2.2.2.const_mul sys.μ |>.exp.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using heΦ z)
        simpa [mul_comm] using hb
      have hcongr_in : ∀ y, ENNReal.ofReal (∫ z, infoStateSeq sys u y K z *
          Real.exp (sys.μ * sys.Φ z)) =
          ∫⁻ z, ENNReal.ofReal (infoStateSeq sys u y K z) *
            ENNReal.ofReal (Real.exp (sys.μ * sys.Φ z)) ∂volume := fun y ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hm_in y) (ae_of_all _ fun z ↦
          mul_nonneg (infoStateSeq_nonneg sys u hρ.nonneg hψ.nonneg hφ.nonneg y K z)
            (Real.exp_pos _).le)]
        refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
        exact ENNReal.ofReal_mul (infoStateSeq_nonneg sys u hρ.nonneg hψ.nonneg hφ.nonneg y K z)
      have hswap : ∫⁻ ω : ControlSpace n K, ENNReal.ofReal (∫ z, infoStateSeq sys u ω.2.2 K z *
          Real.exp (sys.μ * sys.Φ z)) ∂(refMeasure sys) =
          ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u y K z *
            Real.exp (sys.μ * sys.Φ z)) ∂(Measure.pi fun _ ↦ φM) := by
        have hm_a : AEMeasurable (fun ω : ControlSpace n K ↦
            ENNReal.ofReal (∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)))
            (ρM.prod ((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM))) :=
          ((hm_info_y.comp measurable_snd.snd).ennreal_ofReal).aemeasurable
        have hm_b : AEMeasurable (fun p : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
            ENNReal.ofReal (∫ z, infoStateSeq sys u p.2 K z * Real.exp (sys.μ * sys.Φ z)))
            ((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) :=
          ((hm_info_y.comp measurable_snd).ennreal_ofReal).aemeasurable
        rw [refMeasure_def, lintegral_prod _ hm_a]
        dsimp only
        simp_rw [lintegral_prod _ hm_b, lintegral_const, measure_univ, mul_one]
      rw [hswap]
      exact lintegral_congr_ae (ae_of_all _ hcongr_in)
    rw [hleft, hright]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact lintegral_stateTraj_eq_infoStateSeq sys u hsys hu hφHat hl y
      (hsys.2.2.2.2.2.2.2.2.const_mul sys.μ |>.exp.ennreal_ofReal)
  have hint_info : Integrable (fun ω : ControlSpace n K ↦
      ∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) (refMeasure sys) := by
    refine ⟨(hm_info_y.comp measurable_snd.snd).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω : ControlSpace n K ↦
        ‖∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)‖ₑ) =
        fun ω ↦ ENNReal.ofReal
          (∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_info ω.2.2)]
    rw [heq, ← hlin_eq]
    exact hlt_cost
  have hlin_info : ENNReal.ofReal (infoStateCost sys u) =
      ∫⁻ ω, ENNReal.ofReal (∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
        ∂(refMeasure sys) :=
    ofReal_integral_eq_lintegral_ofReal hint_info (ae_of_all _ fun ω ↦ hnn_info ω.2.2)
  have hofReal_eq : ENNReal.ofReal (dmCostRef sys u) = ENNReal.ofReal (infoStateCost sys u) :=
    hlin_cost.trans (hlin_eq.trans hlin_info.symm)
  have h1 : 0 ≤ dmCostRef sys u := integral_nonneg hnn_ref
  have h2 : 0 ≤ infoStateCost sys u := integral_nonneg fun ω ↦ hnn_info ω.2.2
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hofReal_eq

end

end Papers.arxiv_2304_01134
