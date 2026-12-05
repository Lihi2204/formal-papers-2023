module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.LyapunovExitBounds

import PaperLib.Probability.StochasticCalculus.LipschitzSDE
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.HittingTime

/-!
# Global Existence, Uniqueness, and Invariance for the Stochastic SIR Model

This module establishes Section 2.1 of Li and Xiao (`arXiv:2309.08126v1`):
1. **Theorem 2.1** (`Papers.arxiv_2309_08126.thm_global_positive_solution`): for every initial
   condition `(S₀, I₀, R₀) ∈ ℝ₊³`, the stochastic SIR model with media effects admits a
   pathwise-unique global strong solution `(S(t), I(t), R(t)) ∈ ℝ₊³` for all `t ≥ 0` `P`-a.s.,
   constructed by ruling out finite-time exit from `⋃_k Γ_k` via
   `stopped_lyapunov_expectation_le` and gluing the consistent stopped truncated solutions.
2. **Corollary 2.2** (`Papers.arxiv_2309_08126.cor_invariant_simplex`): for every initial
   condition `(S₀, I₀, R₀) ∈ Γ`, the unique global solution remains inside the simplex `Γ` for
   all `t ≥ 0` `P`-a.s.

## Main declarations

* `Papers.arxiv_2309_08126.thm_global_positive_solution`
* `Papers.arxiv_2309_08126.cor_invariant_simplex`

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`, Section 2.1):
  * Theorem 2.1, equations `\label{omega_k}`, and `\label{gronwall}`:
    `thm_global_positive_solution`.
  * Corollary 2.2: `cor_invariant_simplex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

section GlobalExistenceAndInvariance

private lemma lyapunovV_nonneg_of_pos' {s i r : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i) (hr : 0 ≤ r) :
    0 ≤ lyapunovV s i r := by
  rw [lyapunovV_apply]
  positivity

private lemma lyapunovV_bound_at_stopped_exit {k : ℕ} {X : Fin 3 → ℝ}
    (hX_mem : X ∈ gammaBox3 (k + 1)) :
    0 ≤ lyapunovV (X 0) (X 1) (X 2) ∧ lyapunovV (X 0) (X 1) (X 2) ≤ 3 * ((k : ℝ) + 1) := by
  have hm := hX_mem
  rw [mem_gammaBox3_iff, mem_gammaBox_iff, Nat.cast_add, Nat.cast_one] at hm
  have hk1p : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs0 : 0 < X 0 := lt_trans (div_pos one_pos hk1p) hm.1
  have hi0 : 0 < X 1 := lt_trans (div_pos one_pos hk1p) hm.2.2.1
  have hr0 : 0 < X 2 := lt_trans (div_pos one_pos hk1p) hm.2.2.2.2.1
  rw [lyapunovV_apply]
  have h1 : 1 / X 0 ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hs0]; have h1' := (div_lt_iff₀ hk1p).mp hm.1; linarith
  have h2 : 1 / X 1 ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hi0]; have h2' := (div_lt_iff₀ hk1p).mp hm.2.2.1; linarith
  have h3 : 1 / X 2 ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hr0]; have h3' := (div_lt_iff₀ hk1p).mp hm.2.2.2.2.1; linarith
  exact ⟨by positivity, by linarith⟩

/-- **Existence and uniqueness of the global positive solution**:
for every initial value `(S₀, I₀, R₀) ∈ ℝ₊³`, the stochastic SIR model with media effects admits a
pathwise-unique global strong solution `(S(t), I(t), R(t)) ∈ ℝ₊³` for all `t ≥ 0` `P`-a.s. -/
theorem thm_global_positive_solution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hnull0 : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    (p : StochasticSIRParams) {S₀ I₀ R₀ : ℝ}
    (h0 : (S₀, I₀, R₀) ∈ positiveOctant) :
    ∃ S I R : ℝ≥0 → Ω → ℝ,
      IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant) ∧
      (∀ S' I' R' : ℝ≥0 → Ω → ℝ,
        IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S' I' R' →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S' t ω, I' t ω, R' t ω) ∈ positiveOctant) →
        (S ≡ᵐ[P] S') ∧ (I ≡ᵐ[P] I') ∧ (R ≡ᵐ[P] R')) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨k₀, hk₀_one, h0_box_k₀⟩ := exists_k0_mem_gammaBox3 h0
  let hex (k : ℕ) := exists_regular_trunc_solution hB hcB hnull0 p S₀ I₀ R₀ k
  let X_seq (k : ℕ) : Fin 3 → ℝ≥0 → Ω → ℝ := Classical.choose (hex k)
  have hX_sol (k : ℕ) := (Classical.choose_spec (hex k)).1
  have hX0 (k : ℕ) := (Classical.choose_spec (hex k)).2.1
  have hX_cont (k : ℕ) := (Classical.choose_spec (hex k)).2.2.1
  have hX_sa (k : ℕ) := (Classical.choose_spec (hex k)).2.2.2
  let τ_seq (k : ℕ) : Ω → WithTop ℝ≥0 := exitTimeGammaBox (X_seq k) k
  have hτ_st (k : ℕ) : IsStoppingTime ℱ (τ_seq k) :=
    isStoppingTime_exitTimeGammaBox (hX_sa k) (hX_cont k) k
  have h0_box (k : ℕ) (hk : k₀ ≤ k) : (![S₀, I₀, R₀] : Fin 3 → ℝ) ∈ gammaBox3 k :=
    gammaBox3_mono hk₀_one hk h0_box_k₀
  have hcons_ae : ∀ᵐ ω ∂P, ∀ k ≥ k₀, ∀ m ≥ k, ∀ (i : Fin 3) (t : ℝ≥0),
      MeasureTheory.stoppedProcess (X_seq k i) (τ_seq k) t ω =
        MeasureTheory.stoppedProcess (X_seq m i) (τ_seq k) t ω := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro hk
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro hkm
    rw [ae_all_iff]; intro i
    have hk1 : 1 ≤ k := le_trans hk₀_one hk
    have hm1 : 1 ≤ m := le_trans hk1 hkm
    have heq_b : Set.EqOn (truncDrift p ((k : ℝ) + 1)) (truncDrift p ((m : ℝ) + 1))
        (gammaBox3 (k + 1)) := fun x hx ↦ by
      have hx_m : x ∈ gammaBox3 (m + 1) :=
        gammaBox3_mono (Nat.le_add_left 1 k) (Nat.add_le_add_right hkm 1) hx
      rw [(trunc_eqOn_gammaBox3_succ p k).1 hx, (trunc_eqOn_gammaBox3_succ p m).1 hx_m]
    have heq_σ : Set.EqOn (truncDiff p ((k : ℝ) + 1)) (truncDiff p ((m : ℝ) + 1))
        (gammaBox3 (k + 1)) := fun x hx ↦ by
      have hx_m : x ∈ gammaBox3 (m + 1) :=
        gammaBox3_mono (Nat.le_add_left 1 k) (Nat.add_le_add_right hkm 1) hx
      rw [(trunc_eqOn_gammaBox3_succ p k).2 hx, (trunc_eqOn_gammaBox3_succ p m).2 hx_m]
    exact isBrownianSDESystemSolution_stopped_indist_of_eqOn hcB
      (isLipschitzBoundSDECoeff_trunc p (by positivity)).choose_spec.choose_spec.isLipschitzSDECoeff
      (hX_sol k) (hX_sol m) heq_b heq_σ (hτ_st k) (.of_forall fun ω t ht ↦
        closure_gammaBox3_subset hk1 (Nat.lt_succ_self k)
          (mem_closure_gammaBox3_of_le_exitTime (hX_cont k)
            (by convert h0_box k hk using 1; ext j; exact hX0 k j ω) ht)) i
  let B₀ : ℝ := max (S₀ + I₀ + R₀) (p.Λ / p.μ)
  let C : ℝ := p.β * B₀ + 2 * p.μ + p.γ + p.σ ^ 2 * B₀ ^ 2
  have hpop_ae : ∀ᵐ ω ∂P, ∀ k ≥ k₀, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ_seq k ω →
      X_seq k 0 t ω ≤ B₀ ∧ X_seq k 1 t ω ≤ B₀ ∧ X_seq k 2 t ω ≤ B₀ := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro hk
    exact ae_population_bound_up_to_exitTime hcB p (le_trans hk₀_one hk) (hX_sol k)
      (hX0 k) (hX_cont k) (hX_sa k) (h0_box k hk)
  let Ω_cons : Set Ω := {ω |
    (∀ k ≥ k₀, ∀ m ≥ k, ∀ (i : Fin 3) (t : ℝ≥0),
      MeasureTheory.stoppedProcess (X_seq k i) (τ_seq k) t ω =
        MeasureTheory.stoppedProcess (X_seq m i) (τ_seq k) t ω) ∧
    (∀ k ≥ k₀, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ_seq k ω →
      X_seq k 0 t ω ≤ B₀ ∧ X_seq k 1 t ω ≤ B₀ ∧ X_seq k 2 t ω ≤ B₀)}
  have hΩ_cons_null : P Ω_consᶜ = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∈ Ω_cons := by
      filter_upwards [hcons_ae, hpop_ae] with ω h1 h2
      exact ⟨h1, h2⟩
    exact ae_iff.mp hae
  have hX_agree {ω : Ω} (hω : ω ∈ Ω_cons) {k m : ℕ} (hk : k₀ ≤ k) (hkm : k ≤ m)
      {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ τ_seq k ω) (i : Fin 3) :
      X_seq k i t ω = X_seq m i t ω := by
    have h1 := hω.1 k hk m hkm i t
    rwa [MeasureTheory.stoppedProcess_eq_of_le ht, MeasureTheory.stoppedProcess_eq_of_le ht] at h1
  let E_expl (n : ℕ) : Set Ω := {ω ∈ Ω_cons | ∀ k ≥ k₀, τ_seq k ω ≤ (n : ℝ≥0)}
  have hE_expl_null (n : ℕ) : P (E_expl n) = 0 := by
    let V₀ : ℝ := lyapunovV S₀ I₀ R₀
    have hV₀_nn : 0 ≤ V₀ := lyapunovV_nonneg_of_pos' h0.1.le h0.2.1.le h0.2.2.le
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (div_pos p.hΛ p.hμ) (le_max_right _ _)
    have hC_nn : 0 ≤ C := by
      dsimp only [C]; have := p.hβ; have := p.hμ; have := p.hγ; have := p.hσ; positivity
    have hbound_k : ∀ k ≥ max k₀ (⌈B₀⌉₊ + 1),
        (k : ℝ) * P.real (E_expl n) ≤ V₀ * Real.exp (C * (n : ℝ)) := by
      intro k hk
      have hk_k₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
      have hk1 : 1 ≤ k := le_trans hk₀_one hk_k₀
      have hBk : B₀ < (k : ℝ) := by
        have h1 : ⌈B₀⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
        have h2 : (⌈B₀⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil B₀]
      let V_stop := MeasureTheory.stoppedProcess
        (fun t ω ↦ lyapunovV (X_seq k 0 t ω) (X_seq k 1 t ω) (X_seq k 2 t ω)) (τ_seq k)
      have hV_bound (ω : Ω) :
          0 ≤ V_stop (n : ℝ≥0) ω ∧ V_stop (n : ℝ≥0) ω ≤ 3 * ((k : ℝ) + 1) := by
        have hle_min : (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ_seq k ω)) ≤ τ_seq k ω := min_le_right _ _
        let u : ℝ≥0 := (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ_seq k ω)).untop
          (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
        have hu_eq : (u : WithTop ℝ≥0) = min ((n : ℝ≥0) : WithTop ℝ≥0) (τ_seq k ω) :=
          WithTop.coe_untop _ _
        have hm := closure_gammaBox3_subset hk1 (Nat.lt_succ_self k)
          (mem_closure_gammaBox3_of_le_exitTime (hX_cont k)
            (by convert h0_box k hk_k₀ using 1; ext i; exact hX0 k i ω) (hu_eq ▸ hle_min))
        have hb := lyapunovV_bound_at_stopped_exit hm
        have hV_unfold :
            V_stop (n : ℝ≥0) ω = lyapunovV (X_seq k 0 u ω) (X_seq k 1 u ω) (X_seq k 2 u ω) := by
          dsimp [V_stop, MeasureTheory.stoppedProcess]
          have huntop : (min (n : WithTop ℝ≥0) (τ_seq k ω)).untopA = u := by
            rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]
            rfl
          rw [huntop]
        rwa [hV_unfold]
      have hX_stop_sa (i : Fin 3) :
          StronglyAdapted ℱ (MeasureTheory.stoppedProcess (X_seq k i) (τ_seq k)) :=
        (hX_sa k i).stoppedProcess (hX_cont k i) (hτ_st k)
      have hV_sm : StronglyMeasurable (V_stop (n : ℝ≥0)) := by
        have hV_rw : V_stop (n : ℝ≥0) = fun ω ↦
            (MeasureTheory.stoppedProcess (X_seq k 0) (τ_seq k) (n : ℝ≥0) ω)⁻¹ +
            (MeasureTheory.stoppedProcess (X_seq k 1) (τ_seq k) (n : ℝ≥0) ω)⁻¹ +
            (MeasureTheory.stoppedProcess (X_seq k 2) (τ_seq k) (n : ℝ≥0) ω)⁻¹ := by
          ext ω; dsimp [V_stop, MeasureTheory.stoppedProcess]; simp only [one_div]
        rw [hV_rw]
        exact ((measurable_inv.comp ((hX_stop_sa 0 (n : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl)).add
          (measurable_inv.comp ((hX_stop_sa 1 (n : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl))).add
            (measurable_inv.comp
              ((hX_stop_sa 2 (n : ℝ≥0)).measurable.mono (ℱ.le _) le_rfl)) |>.stronglyMeasurable
      have hV_int : Integrable (V_stop (n : ℝ≥0)) P :=
        Integrable.of_bound hV_sm.aestronglyMeasurable (3 * ((k : ℝ) + 1)) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hV_bound ω).1]; exact (hV_bound ω).2)
      have hA_meas : MeasurableSet {ω | τ_seq k ω ≤ (n : ℝ≥0)} :=
        ℱ.le _ _ ((hτ_st k).measurableSet_le (n : ℝ≥0))
      have hA_le : ∀ ω ∈ {ω | τ_seq k ω ≤ (n : ℝ≥0)} ∩ Ω_cons, (k : ℝ) ≤ V_stop (n : ℝ≥0) ω := by
        intro ω hω
        have hτ_le : τ_seq k ω ≤ (n : ℝ≥0) := hω.1
        have hfin : τ_seq k ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le
        obtain ⟨u, hu_eq, hu_not⟩ := exists_exitTimeGammaBox_eq (hX_cont k) hfin
        have hu_le_τ : (u : WithTop ℝ≥0) ≤ τ_seq k ω := hu_eq.symm.le
        have hpop := hω.2.2 k hk_k₀ u hu_le_τ
        have hu_pos : 0 < X_seq k 0 u ω ∧ 0 < X_seq k 1 u ω ∧ 0 < X_seq k 2 u ω := by
          have hm := closure_gammaBox3_subset hk1 (Nat.lt_succ_self k)
            (mem_closure_gammaBox3_of_le_exitTime (hX_cont k)
              (by convert h0_box k hk_k₀ using 1; ext i; exact hX0 k i ω) hu_le_τ)
          rw [mem_gammaBox3_iff, mem_gammaBox_iff, Nat.cast_succ] at hm
          have hk1p : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          exact ⟨lt_trans (div_pos one_pos hk1p) hm.1,
            lt_trans (div_pos one_pos hk1p) hm.2.2.1,
            lt_trans (div_pos one_pos hk1p) hm.2.2.2.2.1⟩
        have hV_val :
            V_stop (n : ℝ≥0) ω = lyapunovV (X_seq k 0 u ω) (X_seq k 1 u ω) (X_seq k 2 u ω) := by
          dsimp [V_stop]
          rw [MeasureTheory.stoppedProcess_eq_of_ge hτ_le]
          have huntop : (τ_seq k ω).untopA = u := by
            rw [WithTop.untopA_eq_untop hfin]
            have hu_eq' : τ_seq k ω = u := hu_eq
            exact WithTop.coe_injective ((WithTop.coe_untop (τ_seq k ω) hfin).trans hu_eq')
          rw [huntop]
        rw [hV_val, lyapunovV_apply]
        have hmin_lt : X_seq k 0 u ω ≤ 1 / (k : ℝ) ∨
            X_seq k 1 u ω ≤ 1 / (k : ℝ) ∨ X_seq k 2 u ω ≤ 1 / (k : ℝ) := by
          by_contra hnot
          push Not at hnot
          apply hu_not
          rw [mem_gammaBox3_iff, mem_gammaBox_iff]
          exact ⟨hnot.1, hpop.1.trans_lt hBk, hnot.2.1, hpop.2.1.trans_lt hBk,
            hnot.2.2, hpop.2.2.trans_lt hBk⟩
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        rcases hmin_lt with hlt | hlt | hlt
        · have hinv : (k : ℝ) ≤ 1 / X_seq k 0 u ω := by
            rw [le_div_iff₀ hu_pos.1]; rw [le_div_iff₀ hkpos] at hlt; linarith
          linarith [div_nonneg one_pos.le hu_pos.2.1.le, div_nonneg one_pos.le hu_pos.2.2.le]
        · have hinv : (k : ℝ) ≤ 1 / X_seq k 1 u ω := by
            rw [le_div_iff₀ hu_pos.2.1]; rw [le_div_iff₀ hkpos] at hlt; linarith
          linarith [div_nonneg one_pos.le hu_pos.1.le, div_nonneg one_pos.le hu_pos.2.2.le]
        · have hinv : (k : ℝ) ≤ 1 / X_seq k 2 u ω := by
            rw [le_div_iff₀ hu_pos.2.2]; rw [le_div_iff₀ hkpos] at hlt; linarith
          linarith [div_nonneg one_pos.le hu_pos.1.le, div_nonneg one_pos.le hu_pos.2.1.le]
      have hA_ae :
          ∀ᵐ ω ∂(P.restrict {ω | τ_seq k ω ≤ (n : ℝ≥0)}), (k : ℝ) ≤ V_stop (n : ℝ≥0) ω := by
        have hcons_rest : ∀ᵐ ω ∂(P.restrict {ω | τ_seq k ω ≤ (n : ℝ≥0)}), ω ∈ Ω_cons := by
          refine ae_restrict_of_ae ?_
          simpa only [Ω_cons, mem_ofPred_eq, not_not] using ae_iff.mpr hΩ_cons_null
        filter_upwards [ae_restrict_mem hA_meas, hcons_rest] with ω hω1 hω2
        exact hA_le ω ⟨hω1, hω2⟩
      have hk_mul_A :
          (k : ℝ) * P.real {ω | τ_seq k ω ≤ (n : ℝ≥0)} ≤ ∫ ω, V_stop (n : ℝ≥0) ω ∂P := by
        calc
          (k : ℝ) * P.real {ω | τ_seq k ω ≤ (n : ℝ≥0)}
            = ∫ _ in {ω | τ_seq k ω ≤ (n : ℝ≥0)}, (k : ℝ) ∂P := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | τ_seq k ω ≤ (n : ℝ≥0)}, V_stop (n : ℝ≥0) ω ∂P :=
                integral_mono_ae (integrableOn_const (by simp)) hV_int.integrableOn hA_ae
          _ ≤ ∫ ω, V_stop (n : ℝ≥0) ω ∂P :=
                setIntegral_le_integral hV_int (.of_forall fun ω ↦ (hV_bound ω).1)
      have hE_sub : E_expl n ⊆ {ω | τ_seq k ω ≤ (n : ℝ≥0)} := fun ω hω ↦ hω.2 k hk_k₀
      have hP_le : P.real (E_expl n) ≤ P.real {ω | τ_seq k ω ≤ (n : ℝ≥0)} :=
        measureReal_mono hE_sub
      have hk_mul : (k : ℝ) * P.real (E_expl n) ≤ ∫ ω, V_stop (n : ℝ≥0) ω ∂P :=
        (mul_le_mul_of_nonneg_left hP_le (Nat.cast_nonneg k)).trans hk_mul_A
      have hEV := stopped_lyapunov_expectation_le hcB p hk1 (hX_sol k) (hX0 k) (hX_cont k)
        (hX_sa k) (h0_box k hk_k₀) (n : ℝ≥0)
      exact hk_mul.trans (by simpa only [V_stop, NNReal.coe_natCast] using hEV)
    by_contra hne
    have hpos_real : 0 < P.real (E_expl n) :=
      ENNReal.toReal_pos hne (measure_ne_top P _)
    obtain ⟨K, hK⟩ := exists_nat_gt (V₀ * Real.exp (C * (n : ℝ)) / P.real (E_expl n))
    let k := max K (max k₀ (⌈B₀⌉₊ + 1))
    have hk1 : k ≥ max k₀ (⌈B₀⌉₊ + 1) := le_max_right _ _
    have hk_gt : V₀ * Real.exp (C * (n : ℝ)) / P.real (E_expl n) < (k : ℝ) :=
      lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left _ _))
    have h1 := hbound_k k hk1
    have h2 : V₀ * Real.exp (C * (n : ℝ)) < (k : ℝ) * P.real (E_expl n) :=
      (div_lt_iff₀ hpos_real).mp hk_gt
    linarith
  let Ω_good : Set Ω := Ω_cons ∩ (⋃ n : ℕ, E_expl n)ᶜ
  have hΩ_good_null : P Ω_goodᶜ = 0 := by
    have hsub : Ω_goodᶜ ⊆ Ω_consᶜ ∪ ⋃ n : ℕ, E_expl n := by
      intro ω hω
      simp only [Ω_good, mem_compl_iff, mem_inter_iff, not_and, not_not] at hω
      by_cases h1 : ω ∈ Ω_cons
      · right; exact hω h1
      · left; exact h1
    exact measure_mono_null hsub
      (measure_union_null hΩ_cons_null (measure_iUnion_null hE_expl_null))
  have hΩ_good_ae : ∀ᵐ ω ∂P, ω ∈ Ω_good := by
    simpa only [Ω_good, mem_inter_iff, mem_compl_iff, not_not] using ae_iff.mpr hΩ_good_null
  have hΩ_good_meas0 : MeasurableSet[ℱ 0] Ω_goodᶜ := hnull0 _ hΩ_good_null
  have hτ_top : ∀ ω ∈ Ω_good, ∀ t : ℝ≥0, ∃ k ≥ k₀, (t : WithTop ℝ≥0) < τ_seq k ω := by
    intro ω hω t
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    have hnot : ω ∉ E_expl n := fun hmem ↦ hω.2 (mem_iUnion.mpr ⟨n, hmem⟩)
    simp only [E_expl, mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    obtain ⟨k, hk, hgt⟩ := hnot hω.1
    exact ⟨k, hk, lt_trans (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by simpa using hn))) hgt⟩
  classical
  let idx (t : ℝ≥0) (ω : Ω) : ℕ :=
    if hω : ω ∈ Ω_good then Nat.find (hτ_top ω hω t) else k₀
  have hidx_spec {t : ℝ≥0} {ω : Ω} (hω : ω ∈ Ω_good) :
      k₀ ≤ idx t ω ∧ (t : WithTop ℝ≥0) < τ_seq (idx t ω) ω := by
    simp only [idx, hω, ↓reduceDIte]; exact Nat.find_spec (hτ_top ω hω t)
  have hidx_preimage (t : ℝ≥0) (k : ℕ) :
      idx t ⁻¹' {k} =
        if k < k₀ then ∅
        else if k = k₀ then
          Ω_goodᶜ ∪ (Ω_good ∩ {ω | (t : WithTop ℝ≥0) < τ_seq k₀ ω})
        else
          Ω_good ∩ ({ω | (t : WithTop ℝ≥0) < τ_seq k ω} ∩
            ⋂ j ∈ Finset.Ico k₀ k, {ω | τ_seq j ω ≤ (t : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hk_lt : k < k₀
    · rw [ite_eq_left hk_lt]
      simp only [mem_empty_iff_false, iff_false]
      intro hidx
      by_cases hω : ω ∈ Ω_good
      · have hge := (hidx_spec (t := t) hω).1; omega
      · simp only [idx, hω, dite_false] at hidx; omega
    · rw [ite_eq_right hk_lt]
      by_cases hk_eq : k = k₀
      · subst hk_eq; rw [ite_eq_left rfl]
        by_cases hω : ω ∈ Ω_good
        · simp only [Set.mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, hω,
            not_true_eq_false, true_and, false_or, idx, ↓reduceDIte]
          exact ⟨fun h ↦ h ▸ (Nat.find_spec (hτ_top ω hω t)).2,
            fun hlt ↦ le_antisymm (Nat.find_min' (hτ_top ω hω t) ⟨le_rfl, hlt⟩)
              (Nat.find_spec (hτ_top ω hω t)).1⟩
        · simp only [Set.mem_union, mem_compl_iff, mem_inter_iff, hω, not_false_eq_true, false_and,
            or_false, idx, dite_false]
      · rw [ite_eq_right hk_eq]
        have hk_gt : k₀ < k := lt_of_le_of_ne (Nat.le_of_not_lt hk_lt) (Ne.symm hk_eq)
        by_cases hω : ω ∈ Ω_good
        · simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_Ico, hω, true_and,
            idx, ↓reduceDIte]
          refine ⟨fun h ↦ ⟨h ▸ (Nat.find_spec (hτ_top ω hω t)).2, fun j hj ↦ ?_⟩, ?_⟩
          · by_contra hlt; push Not at hlt
            have hle := Nat.find_min' (hτ_top ω hω t) ⟨hj.1, hlt⟩; omega
          · rintro ⟨hlt, hmin⟩
            refine le_antisymm (Nat.find_min' (hτ_top ω hω t) ⟨hk_gt.le, hlt⟩) ?_
            by_contra hlt2; push Not at hlt2
            have hspec := Nat.find_spec (hτ_top ω hω t)
            exact absurd hspec.2 (not_lt_of_ge (hmin _ ⟨hspec.1, hlt2⟩))
        · simp only [mem_inter_iff, hω, false_and, idx, dite_false]
          exact iff_false_intro (Ne.symm hk_eq)
  have hidx_meas_set (t : ℝ≥0) (k : ℕ) : MeasurableSet[ℱ t] (idx t ⁻¹' {k}) := by
    rw [hidx_preimage t k]
    have hΩg_meas : MeasurableSet[ℱ t] Ω_good :=
      compl_compl Ω_good ▸ (ℱ.mono bot_le _ hΩ_good_meas0).compl
    split_ifs with h1 h2
    · exact @MeasurableSet.empty Ω (ℱ t)
    · refine MeasurableSet.union (ℱ.mono bot_le _ hΩ_good_meas0) (MeasurableSet.inter hΩg_meas ?_)
      have hc : {ω | (t : WithTop ℝ≥0) < τ_seq k₀ ω} = {ω | τ_seq k₀ ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; exact not_le.symm
      rw [hc]
      exact ((hτ_st k₀).measurableSet_le t).compl
    · refine MeasurableSet.inter hΩg_meas (MeasurableSet.inter ?_ ?_)
      · have hc : {ω | (t : WithTop ℝ≥0) < τ_seq k ω} = {ω | τ_seq k ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
          ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; exact not_le.symm
        rw [hc]
        exact ((hτ_st k).measurableSet_le t).compl
      · exact Finset.measurableSet_biInter _ fun j _ ↦ (hτ_st j).measurableSet_le t
  let X_glob (i : Fin 3) (t : ℝ≥0) (ω : Ω) : ℝ :=
    if ω ∈ Ω_good then X_seq (idx t ω) i t ω else (![S₀, I₀, R₀] : Fin 3 → ℝ) i
  have hX_glob_eq {t : ℝ≥0} {ω : Ω} (hω : ω ∈ Ω_good) {k : ℕ} (hk : k₀ ≤ k)
      (ht : (t : WithTop ℝ≥0) ≤ τ_seq k ω) (i : Fin 3) :
      X_glob i t ω = X_seq k i t ω := by
    dsimp [X_glob]
    rw [ite_eq_left hω]
    obtain ⟨hk_idx, ht_idx⟩ := hidx_spec hω
    rcases le_total (idx t ω) k with hle | hge
    · exact hX_agree hω.1 hk_idx hle ht_idx.le i
    · exact (hX_agree hω.1 hk hge ht i).symm
  have hX_glob_sa (i : Fin 3) : StronglyAdapted ℱ (X_glob i) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    rw [stronglyMeasurable_iff_measurable]
    have hX_ite : X_glob i t = fun ω ↦
        if ω ∈ Ω_goodᶜ then (![S₀, I₀, R₀] : Fin 3 → ℝ) i else X_seq (idx t ω) i t ω := by
      ext ω; by_cases hω : ω ∈ Ω_good <;> simp [X_glob, hω]
    rw [hX_ite]
    refine Measurable.ite (ℱ.mono bot_le _ hΩ_good_meas0) measurable_const ?_
    rw [measurable_iff_comap_le]
    rintro _ ⟨s, hs, rfl⟩
    have hpre : (fun ω ↦ X_seq (idx t ω) i t ω) ⁻¹' s =
        ⋃ k : ℕ, (idx t ⁻¹' {k}) ∩ ((fun ω ↦ X_seq k i t ω) ⁻¹' s) := by
      ext ω; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hidx_meas_set t k).inter ((hX_sa k i t).measurable hs)
  have hX_glob_cont (i : Fin 3) (ω : Ω) : Continuous (fun t ↦ X_glob i t ω) := by
    by_cases hω : ω ∈ Ω_good
    · rw [continuous_iff_continuousAt]
      intro t₀
      obtain ⟨k, hk, hlt⟩ := hτ_top ω hω t₀
      have hU_nhds : {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ_seq k ω} ∈ 𝓝 t₀ := by
        cases hτw : τ_seq k ω with
        | top => simpa only [WithTop.coe_lt_top, ofPred_true] using Filter.univ_mem
        | coe u =>
            have ht₀u : t₀ < u := WithTop.coe_lt_coe.mp (hτw ▸ hlt)
            exact Filter.mem_of_superset (Iio_mem_nhds ht₀u) fun t ht ↦ WithTop.coe_lt_coe.mpr ht
      refine ContinuousAt.congr (hX_cont k i ω).continuousAt ?_
      filter_upwards [hU_nhds] with t ht
      exact (hX_glob_eq hω hk ht.le i).symm
    · have heq : (fun t ↦ X_glob i t ω) = fun _ ↦ (![S₀, I₀, R₀] : Fin 3 → ℝ) i := by
        ext t; dsimp [X_glob]; rw [ite_eq_right hω]
      rw [heq]; exact continuous_const
  have hX_glob_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (X_glob 0 t ω, X_glob 1 t ω, X_glob 2 t ω) ∈ positiveOctant := by
    filter_upwards [hΩ_good_ae] with ω hω t
    obtain ⟨hk_idx, ht_idx⟩ := hidx_spec hω
    have hmem := mem_gammaBox3_of_lt_exitTime (hX_cont (idx t ω)) ht_idx
    rw [mem_gammaBox3_iff, mem_gammaBox_iff] at hmem
    have hglob_eq (i : Fin 3) : X_glob i t ω = X_seq (idx t ω) i t ω := by
      dsimp [X_glob]; rw [ite_eq_left hω]
    rw [hglob_eq 0, hglob_eq 1, hglob_eq 2]
    have h0k : (0 : ℝ) < 1 / (idx t ω : ℝ) := by
      have hkpos : (0 : ℝ) < (idx t ω : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_le_iff.mp hk₀_one) hk_idx)
      positivity
    exact ⟨lt_trans h0k hmem.1, lt_trans h0k hmem.2.2.1, lt_trans h0k hmem.2.2.2.2.1⟩
  have hX_glob_pred (i : Fin 3) : IsStronglyPredictable ℱ (X_glob i) :=
    (hX_glob_sa i).isStronglyPredictable_of_continuous (hX_glob_cont i)
  have hX_glob_vec_meas : @Measurable (ℝ≥0 × Ω) (Fin 3 → ℝ) ℱ.predictable _
      (fun q ↦ ![X_glob 0 q.1 q.2, X_glob 1 q.1 q.2, X_glob 2 q.1 q.2]) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [measurable_pi_iff]
    intro j; fin_cases j <;> exact (hX_glob_pred _).measurable
  have hX_glob_init : ∀ᵐ ω ∂P,
      X_glob 0 0 ω = S₀ ∧ X_glob 1 0 ω = I₀ ∧ X_glob 2 0 ω = R₀ := by
    filter_upwards [hΩ_good_ae] with ω hω
    have h00 : (0 : WithTop ℝ≥0) ≤ τ_seq k₀ ω := WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
    rw [hX_glob_eq hω le_rfl h00 0, hX_glob_eq hω le_rfl h00 1, hX_glob_eq hω le_rfl h00 2]
    exact ⟨hX0 k₀ 0 ω, hX0 k₀ 1 ω, hX0 k₀ 2 ω⟩
  have continuous_sirDrift (i : Fin 3) : Continuous (fun x : Fin 3 → ℝ ↦ sirDrift p x i) := by
    fin_cases i
    · simp only [Fin.zero_eta, sirDrift_zero]; fun_prop
    · simp only [Fin.mk_one, sirDrift_one]; fun_prop
    · simp only [Fin.reduceFinMk, sirDrift_two]; fun_prop
  have continuous_sirDiff (i : Fin 3) : Continuous (fun x : Fin 3 → ℝ ↦ sirDiff p x i) := by
    fin_cases i
    · simp only [Fin.zero_eta, sirDiff_zero]; fun_prop
    · simp only [Fin.mk_one, sirDiff_one]; fun_prop
    · simp only [Fin.reduceFinMk, sirDiff_two]; fun_prop
  have hsir_drift_pred (i : Fin 3) :
      IsStronglyPredictable ℱ
        (fun t ω ↦ sirDrift p ![X_glob 0 t ω, X_glob 1 t ω, X_glob 2 t ω] i) :=
    ((continuous_sirDrift i).measurable.comp hX_glob_vec_meas).stronglyMeasurable
  have hsir_diff_pred (i : Fin 3) :
      IsStronglyPredictable ℱ
        (fun t ω ↦ sirDiff p ![X_glob 0 t ω, X_glob 1 t ω, X_glob 2 t ω] i) :=
    ((continuous_sirDiff i).measurable.comp hX_glob_vec_meas).stronglyMeasurable
  have hsir_drift_int (i : Fin 3) :
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
        (fun s ↦ sirDrift p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i)
        (Set.Ioc 0 T) nnvolume := by
    filter_upwards with ω T
    have hcont : Continuous
        (fun s : ℝ≥0 ↦ sirDrift p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i) :=
      (continuous_sirDrift i).comp
        (continuous_pi_iff.mpr fun j ↦ by fin_cases j <;> exact hX_glob_cont _ ω)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsir_diff_loc (i : Fin 3) :
      LocallyBrownianIntegrable ℱ P
        (fun t ω ↦ sirDiff p ![X_glob 0 t ω, X_glob 1 t ω, X_glob 2 t ω] i) := by
    refine ⟨hsir_diff_pred i, .of_forall fun ω T ↦ ?_⟩
    have hcont : Continuous
        (fun s : ℝ≥0 ↦ sirDiff p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i) :=
      (continuous_sirDiff i).comp
        (continuous_pi_iff.mpr fun j ↦ by fin_cases j <;> exact hX_glob_cont _ ω)
    have hint : IntegrableOn
        (fun s ↦ (sirDiff p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i) ^ 2)
        (Set.Ioc 0 T) nnvolume :=
      (hcont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmem := (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable.restrict).mpr hint
    rwa [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc T] at hmem
  have hX_glob_ito (i : Fin 3) : IsItoProcess ℱ B P (X_glob i)
      (fun t ω ↦ sirDrift p ![X_glob 0 t ω, X_glob 1 t ω, X_glob 2 t ω] i)
      (fun t ω ↦ sirDiff p ![X_glob 0 t ω, X_glob 1 t ω, X_glob 2 t ω] i) := by
    refine ⟨hB, hcB, hX_glob_pred i, .of_forall (hX_glob_cont i),
      hsir_drift_pred i, hsir_drift_int i, hsir_diff_loc i, ?_⟩
    have hdecomp_k (k : ℕ) (hk : k₀ ≤ k) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X_glob i t ω = X_glob i 0 ω +
          (∫ s in Set.Ioc 0 t,
            sirDrift p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i ∂nnvolume) +
          hB.localItoIntegral
            (fun s ω ↦ sirDiff p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i) t ω ∨
        τ_seq k ω < (t : WithTop ℝ≥0) := by
      have hk1 : 1 ≤ k := le_trans hk₀_one hk
      have hXk_pred : IsStronglyPredictable ℱ (X_seq k i) :=
        (hX_sa k i).isStronglyPredictable_of_continuous (hX_cont k i)
      have hXk_ito := ((isBrownianSDESystemSolution_iff.mp (hX_sol k)) i).isItoProcess
        hcB hXk_pred
      let μ_sir : ℝ≥0 → Ω → ℝ :=
        fun s ω ↦ sirDrift p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i
      let σ_sir : ℝ≥0 → Ω → ℝ :=
        fun s ω ↦ sirDiff p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i
      have hloc_agree : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ_seq k ω →
          hB.localItoIntegral
            (fun s ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i) t ω =
            hB.localItoIntegral σ_sir t ω := by
        let σ₁_stop : ℝ≥0 → Ω → ℝ := fun s ω ↦
          if (s : WithTop ℝ≥0) ≤ τ_seq k ω then
            truncDiff p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i else 0
        let σ₂_stop : ℝ≥0 → Ω → ℝ := fun s ω ↦
          if (s : WithTop ℝ≥0) ≤ τ_seq k ω then σ_sir s ω else 0
        have hσ₁_loc : LocallyBrownianIntegrable ℱ P σ₁_stop :=
          hXk_ito.locallyBrownianIntegrable_diff.ite_le (hτ_st k)
        have hσ₂_loc : LocallyBrownianIntegrable ℱ P σ₂_stop :=
          (hsir_diff_loc i).ite_le (hτ_st k)
        have hstop₁ := hB.stoppedProcess_localItoIntegral_indist hcB
          hXk_ito.locallyBrownianIntegrable_diff (hτ_st k)
        have hstop₂ := hB.stoppedProcess_localItoIntegral_indist hcB (hsir_diff_loc i) (hτ_st k)
        have hdiff_zero := ae_all_iff.mpr fun q : ℚ ↦
          hB.localItoIntegral_eq_zero_on_event_ae hcB (hσ₁_loc.sub hσ₂_loc) (q : ℝ).toNNReal
        filter_upwards [hΩ_good_ae, hstop₁, hstop₂,
          hB.ae_continuous_localItoIntegral hcB (hσ₁_loc.sub hσ₂_loc),
          hdiff_zero, hB.localItoIntegral_sub_indist hcB hσ₁_loc hσ₂_loc]
          with ω hω hst₁ hst₂ hc_diff hzq hsub t ht
        have h_agree_s : ∀ s : ℝ≥0, σ₁_stop s ω = σ₂_stop s ω := fun s ↦ by
          dsimp only [σ₁_stop, σ₂_stop]
          by_cases hs : (s : WithTop ℝ≥0) ≤ τ_seq k ω
          · simp only [hs, ↓reduceIte]
            have hm := closure_gammaBox3_subset hk1 (Nat.lt_succ_self k)
              (mem_closure_gammaBox3_of_le_exitTime (hX_cont k)
                (by convert h0_box k hk using 1; ext j; exact hX0 k j ω) hs)
            rw [(trunc_eqOn_gammaBox3_succ p k).2 hm]
            have h0s := (hX_glob_eq hω hk hs 0).symm
            have h1s := (hX_glob_eq hω hk hs 1).symm
            have h2s := (hX_glob_eq hω hk hs 2).symm
            have heqv : (fun j ↦ X_seq k j s ω) = ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] := by
              ext j; fin_cases j <;> simp [h0s, h1s, h2s]
            rw [heqv]
          · simp only [hs, ite_false]
        have hq0 : ∀ q : ℚ, hB.localItoIntegral (σ₁_stop - σ₂_stop) (q : ℝ).toNNReal ω = 0 :=
          fun q ↦ hzq q fun s _ ↦ sub_eq_zero.mpr (h_agree_s s)
        have hcl : (t : ℝ≥0) ∈ closure (Set.range (fun q : ℚ ↦ (q : ℝ).toNNReal)) := by
          rw [mem_closure_iff_nhds]; intro U hU
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
          obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
          refine ⟨(q : ℝ).toNNReal, hball ?_, ⟨q, rfl⟩⟩
          rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal q (le_trans t.coe_nonneg hq1.le),
            abs_of_nonneg (sub_nonneg.mpr hq1.le)]
          linarith
        have h0 : hB.localItoIntegral (σ₁_stop - σ₂_stop) t ω = 0 :=
          (isClosed_eq hc_diff continuous_const).closure_subset_iff.mpr
            (by rintro _ ⟨q, rfl⟩; exact hq0 q) hcl
        have hsub_t : hB.localItoIntegral (σ₁_stop - σ₂_stop) t ω =
            hB.localItoIntegral σ₁_stop t ω - hB.localItoIntegral σ₂_stop t ω := hsub t
        have hloc₁ : hB.localItoIntegral
            (fun s ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i) t ω =
            hB.localItoIntegral σ₁_stop t ω := by
          simpa only [MeasureTheory.stoppedProcess_eq_of_le ht] using hst₁ t
        have hloc₂ : hB.localItoIntegral σ_sir t ω = hB.localItoIntegral σ₂_stop t ω := by
          simpa only [MeasureTheory.stoppedProcess_eq_of_le ht] using hst₂ t
        linarith
      filter_upwards [hΩ_good_ae, hXk_ito.eq_indist, hloc_agree]
        with ω hω hXkeq hloc_ag t
      by_cases ht : (t : WithTop ℝ≥0) ≤ τ_seq k ω
      · left
        have hloc : hB.localItoIntegral
            (fun s ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i) t ω =
            hB.localItoIntegral
              (fun s ω ↦ sirDiff p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i) t ω :=
          hloc_ag t ht
        have h1 : X_seq k i t ω = X_seq k i 0 ω +
            (∫ s in Set.Ioc 0 t, truncDrift p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i ∂nnvolume) +
            hB.localItoIntegral
              (fun s ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i) t ω :=
          hXkeq t
        rw [hX_glob_eq hω hk ht i,
          hX_glob_eq hω hk (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le) i]
        have hint : ∫ s in Set.Ioc 0 t,
            truncDrift p ((k : ℝ) + 1) (fun j ↦ X_seq k j s ω) i ∂nnvolume =
            ∫ s in Set.Ioc 0 t,
              sirDrift p ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] i ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_le : (s : WithTop ℝ≥0) ≤ τ_seq k ω := (WithTop.coe_le_coe.mpr hs.2).trans ht
          have hm := closure_gammaBox3_subset hk1 (Nat.lt_succ_self k)
            (mem_closure_gammaBox3_of_le_exitTime (hX_cont k)
              (by convert h0_box k hk using 1; ext j; exact hX0 k j ω) hs_le)
          rw [(trunc_eqOn_gammaBox3_succ p k).1 hm]
          have h0s := (hX_glob_eq hω hk hs_le 0).symm
          have h1s := (hX_glob_eq hω hk hs_le 1).symm
          have h2s := (hX_glob_eq hω hk hs_le 2).symm
          have heqv : (fun j ↦ X_seq k j s ω) = ![X_glob 0 s ω, X_glob 1 s ω, X_glob 2 s ω] := by
            ext j; fin_cases j <;> simp [h0s, h1s, h2s]
          rw [heqv]
        rw [h1, hloc, hint]
      · exact Or.inr (lt_of_not_ge ht)
    have hdecomp_all := ae_all_iff.mpr fun n : ℕ ↦ hdecomp_k (k₀ + n) (Nat.le_add_right k₀ n)
    filter_upwards [hΩ_good_ae, hdecomp_all] with ω hω hdec t
    obtain ⟨k, hk, hlt⟩ := hτ_top ω hω t
    obtain ⟨n, rfl⟩ : ∃ n, k = k₀ + n := ⟨k - k₀, by omega⟩
    rcases hdec n t with h | hbad
    · exact h
    · exact absurd hlt (not_lt_of_gt hbad)
  have hsol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ (X_glob 0) (X_glob 1) (X_glob 2) :=
    ⟨hX_glob_init, hX_glob_ito 0, hX_glob_ito 1, hX_glob_ito 2⟩
  refine ⟨X_glob 0, X_glob 1, X_glob 2, hsol, hX_glob_pos, fun S' I' R' hsol' hpos' ↦ ?_⟩
  exact hsol.indist_of_ae_pos hnull0 hsol' hX_glob_pos hpos'

/-- **Forward invariance of the simplex `Γ`** (Corollary 2.2): for every initial value
`(S₀, I₀, R₀) ∈ Γ`, the unique global positive strong solution remains in `Γ` for all `t ≥ 0`
`P`-a.s. -/
theorem cor_invariant_simplex
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hnull0 : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    (p : StochasticSIRParams) {S₀ I₀ R₀ : ℝ}
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex) :
    ∃ S I R : ℝ≥0 → Ω → ℝ,
      IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ p.invariantSimplex) ∧
      (∀ S' I' R' : ℝ≥0 → Ω → ℝ,
        IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S' I' R' →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S' t ω, I' t ω, R' t ω) ∈ positiveOctant) →
        (S ≡ᵐ[P] S') ∧ (I ≡ᵐ[P] I') ∧ (R ≡ᵐ[P] R')) := by
  have h0_oct : (S₀, I₀, R₀) ∈ positiveOctant := ⟨h0.1.1, h0.1.2.1, h0.1.2.2⟩
  obtain ⟨S, I, R, hsol, hpos, huniq⟩ :=
    thm_global_positive_solution hB hcB hnull0 p h0_oct
  exact ⟨S, I, R, hsol, hsol.ae_mem_invariantSimplex_of_ae_pos h0 hpos, huniq⟩

end GlobalExistenceAndInvariance

end Papers.arxiv_2309_08126

end
