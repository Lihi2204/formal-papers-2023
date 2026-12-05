module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Weighted Domination
   and Colouring in Random Graphs", arXiv:2301.05385, https://arxiv.org/abs/2301.05385. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05385.ConstrainedColoring

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Weighted Colouring Number of Inhomogeneous Random Graphs

This module formalizes the probabilistic upper bounds on the weighted colouring number $\chi_w(G)$
under independent identically distributed edge weights with finite $2s$-th moment from Section 3
(`\section{Constrained Colouring}`, `\label{sec_col}`) of Ghurumuruhan Ganesan,
*Weighted Domination and Colouring in Random Graphs* (`arXiv:2301.05385v1`), under standard Lean
axioms:

1. **Local vertex-averaged edge-probability regime (`\label{thm_grl}`(a), `\label{rgg_chi_w}`)**:
   - `randomWeightedColoringNumber_local_bound` and
     `randomWeightedColoringNumber_local_bound_forall`: when every vertex $u$ satisfies
     $C_1 n^{-\beta} \le p_{\mathrm{av}}(u) \le C_2 n^{-\beta}$ ($0 < \beta < 1$) and $s \ge 1$
     satisfies $s (1 - \beta) > 1$, the good event $E_{\mathrm{good}}(C, 1 - \beta,
     s(1 - \beta) - 1)$ holds with probability at least $1 - \exp(-C^{-1} n^{1 - \beta})$.
   - `randomWeightedColoringNumber_local_bound_pi`: specialization to the canonical product
     probability measure `Measure.pi (fun _ : Sym2 (Fin n) ↦ ν)`.
2. **Global averaged edge-probability regime (`\label{thm_grl}`(b), `\label{e_good}`)**:
   - `randomWeightedColoringNumber_global_bound` and
     `randomWeightedColoringNumber_global_bound_forall`: when the overall averaged edge
     probability satisfies $C_1 n^{-\beta} \le p_{\mathrm{av}} \le C_2 n^{-\beta}$ with
     $2 / s < \beta < 1$ and $0 < \gamma < \beta / 2 - 1 / s$, the good event
     $E_{\mathrm{good}}(D, 1 - \gamma, \beta)$ holds with probability at least
     $1 - \exp(-D^{-1} n^{2 - \beta})$.
   - `randomWeightedColoringNumber_global_bound_pi`: specialization to the canonical product
     probability measure `Measure.pi (fun _ : Sym2 (Fin n) ↦ ν)`.

## Main declarations

- `randomWeightedColoringNumber_local_bound`
- `randomWeightedColoringNumber_local_bound_forall`
- `randomWeightedColoringNumber_local_bound_pi`
- `randomWeightedColoringNumber_global_bound`
- `randomWeightedColoringNumber_global_bound_forall`
- `randomWeightedColoringNumber_global_bound_pi`

## Source correspondence

Corresponds to Section 3 (`\label{sec_col}`, lines 528–609) of
`main.tex`:
- `\label{thm_grl}`(a), `\label{rgg_chi_w}`, `\label{nei_est}`, `\label{legally_blonde}`,
  `\label{leg_blonde2}`, `\label{legally_blonde3}` (lines 528–532, 558–581):
  `randomWeightedColoringNumber_local_bound`, `randomWeightedColoringNumber_local_bound_forall`,
  `randomWeightedColoringNumber_local_bound_pi`.
- `\label{thm_grl}`(b), `\label{e_good}`, `\label{e_edge_est}`, `\label{w_tot_est}`,
  `\label{e_wt_est}`, `\label{e_tot_est}` (lines 533–536, 585–608):
  `randomWeightedColoringNumber_global_bound`, `randomWeightedColoringNumber_global_bound_forall`,
  `randomWeightedColoringNumber_global_bound_pi`.
-/

public section

namespace Papers.arxiv_2301_05385

open MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Finset _root_.ProbabilityTheory unitInterval

/-! ### 1. Private Helpers -/

section Helpers

private lemma rpow_one_sub_eq_mul_inv {x β : ℝ} (hx : 0 < x) :
    x ^ (1 - β) = x * (x ^ β)⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hx.le]

private lemma ae_all_edgeSet_one_le {n : ℕ} {Ωw : Type*} [MeasurableSpace Ωw]
    (Pw : Measure Ωw) {ν : Measure ℝ}
    (W : Sym2 (Fin n) → Ωw → ℝ)
    (hmap : ∀ e, Measure.map (W e) Pw = ν)
    (hmeas : ∀ e, AEMeasurable (W e) Pw)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x) (G : SimpleGraph (Fin n)) :
    ∀ᵐ ωw ∂Pw, ∀ e ∈ G.edgeSet, 1 ≤ W e ωw := by
  rw [ae_ball_iff (Set.toFinite G.edgeSet).countable]
  intro e _
  have h' : ∀ᵐ x ∂Measure.map (W e) Pw, 1 ≤ x := (hmap e).symm ▸ h1
  exact ae_of_ae_map (hmeas e) h'

private lemma weightedColoringGoodEvent_measureReal_all_nat_of_eventually.{u}
    {ν : Measure ℝ}
    {ε₁ ε₂ rate : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {Pred : (n : ℕ) → (Sym2 (Fin n) → unitInterval) → Prop}
    {C : ℝ} (hC : 0 < C)
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval), Pred n p →
        ∀ {Ωw : Type u} [MeasurableSpace Ωw] (Pw : Measure Ωw) [IsProbabilityMeasure Pw]
          (W : Sym2 (Fin n) → Ωw → ℝ),
          iIndepFun W Pw →
          (∀ e, Measure.map (W e) Pw = ν) →
          (∀ e, AEMeasurable (W e) Pw) →
          1 - Real.exp (-C⁻¹ * (n : ℝ) ^ rate) ≤
            (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
              (weightedColoringGoodEvent Pw W C ε₁ ε₂)) :
    ∃ C' > 0, ∀ (n : ℕ) (p : Sym2 (Fin n) → unitInterval), Pred n p →
      ∀ {Ωw : Type u} [MeasurableSpace Ωw] (Pw : Measure Ωw) [IsProbabilityMeasure Pw]
        (W : Sym2 (Fin n) → Ωw → ℝ),
        iIndepFun W Pw →
        (∀ e, Measure.map (W e) Pw = ν) →
        (∀ e, AEMeasurable (W e) Pw) →
        1 - Real.exp (-C'⁻¹ * (n : ℝ) ^ rate) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            (weightedColoringGoodEvent Pw W C' ε₁ ε₂) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  set C' : ℝ := max C ((N₀ : ℝ) ^ ε₂)
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  have hCC' : C ≤ C' := le_max_left _ _
  refine ⟨C', hC'_pos, fun n p hp Ωw _ Pw _ W hindep hmap hmeas ↦ ?_⟩
  let μG := SimpleGraph.inhomogeneousRandomMeasure (Fin n) p
  by_cases hn : N₀ ≤ n
  · have hbase := hN₀ n hn p hp Pw W hindep hmap hmeas
    have hmono : μG.real (weightedColoringGoodEvent Pw W C ε₁ ε₂) ≤
        μG.real (weightedColoringGoodEvent Pw W C' ε₁ ε₂) :=
      measureReal_mono (weightedColoringGoodEvent_mono_const Pw W hCC' ε₁ ε₂)
    have hinv : C'⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hC'_pos hC).mpr hCC'
    have hexp : Real.exp (-C⁻¹ * (n : ℝ) ^ rate) ≤ Real.exp (-C'⁻¹ * (n : ℝ) ^ rate) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) rate])
    linarith
  · have huniv : weightedColoringGoodEvent Pw W C' ε₁ ε₂ = Set.univ := by
      ext G
      simp only [mem_weightedColoringGoodEvent_iff, Set.mem_univ, iff_true]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have h0_1 : (0 : ℝ) ^ ε₁ = 0 := Real.zero_rpow hε₁.ne'
        have h0_2 : (0 : ℝ) ^ ε₂ = 0 := Real.zero_rpow hε₂.ne'
        simp only [Nat.cast_zero, h0_1, h0_2, div_zero, sub_zero, mul_zero]
        have hGbot : G = ⊥ := Subsingleton.elim _ _
        subst hGbot
        have hχ : ∀ ωw, (@SimpleGraph.weightedColoringNumber (Fin 0) _ ⊥
            (Classical.decRel (⊥ : SimpleGraph (Fin 0)).Adj) (fun e ↦ W e ωw) : ℝ) ≤ 0 :=
          fun ωw ↦ by
            rw [weightedColoringNumber_eq_classical (⊥ : SimpleGraph (Fin 0)) (fun e ↦ W e ωw),
              SimpleGraph.weightedColoringNumber_eq_zero_of_edgeFinset_empty
                (Subsingleton.elim _ _),
              Nat.cast_zero]
        have hset : {ωw | (@SimpleGraph.weightedColoringNumber (Fin 0) _ ⊥
            (Classical.decRel (⊥ : SimpleGraph (Fin 0)).Adj)
            (fun e ↦ W e ωw) : ℝ) ≤ 0} = Set.univ := Set.eq_univ_of_forall hχ
        rw [hset, probReal_univ]
      · have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hpow_pos : 0 < (n : ℝ) ^ ε₂ := Real.rpow_pos_of_pos hn_rpos ε₂
        have hpow_le : (n : ℝ) ^ ε₂ ≤ C' :=
          (Real.rpow_le_rpow hn_rpos.le (by exact_mod_cast (show n ≤ N₀ by omega)) hε₂.le).trans
            (le_max_right _ _)
        have hdiv : 1 ≤ C' / (n : ℝ) ^ ε₂ := (one_le_div hpow_pos).mpr hpow_le
        exact le_trans (by linarith) measureReal_nonneg
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-C'⁻¹ * (n : ℝ) ^ rate)]

end Helpers

/-! ### 2. Local Vertex-Averaged Regime -/

section LocalBound

/-- Asymptotic stretched-exponential probability bound for the weighted colouring number in the
local vertex-averaged edge-probability regime: if each vertex $u$ satisfies
$C_1 n^{-\beta} \le p_{\mathrm{av}}(u) \le C_2 n^{-\beta}$ ($0 < \beta < 1$) and the i.i.d. edge
weights $W(e) \ge 1$ have finite $2s$-th moment with $s (1 - \beta) > 1$, then for all
sufficiently large $n$, the good event $E_{\mathrm{good}}(C, 1 - \beta, s(1 - \beta) - 1)$ occurs
with probability at least $1 - \exp(-C^{-1} n^{1 - \beta})$. -/
theorem randomWeightedColoringNumber_local_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x)
    {C₁ C₂ β : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ0 : 0 < β) (hβ1 : β < 1) (_hsβ : 1 < (s : ℝ) * (1 - β)) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval),
        (∀ u : Fin n, C₁ / (n : ℝ) ^ β ≤ vertexAvgEdgeProb p u ∧
          vertexAvgEdgeProb p u ≤ C₂ / (n : ℝ) ^ β) →
        ∀ {Ωw : Type*} [MeasurableSpace Ωw] (Pw : Measure Ωw) [IsProbabilityMeasure Pw]
          (W : Sym2 (Fin n) → Ωw → ℝ),
          iIndepFun W Pw →
          (∀ e, Measure.map (W e) Pw = ν) →
          (∀ e, AEMeasurable (W e) Pw) →
          1 - Real.exp (-C⁻¹ * (n : ℝ) ^ (1 - β)) ≤
            (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
              (weightedColoringGoodEvent Pw W C (1 - β) ((s : ℝ) * (1 - β) - 1)) := by
  obtain ⟨K₀, hK₀, hros⟩ :=
    ProbabilityTheory.exists_const_measureReal_sum_ge_two_mul_le_div_pow ν hs hmem h1
  have h1le_2s : (1 : ℝ≥0∞) ≤ (2 * s : ℝ≥0∞) := by
    have : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    exact this.trans (le_mul_of_one_le_right' (by exact_mod_cast hs))
  have hint_ν : Integrable (id : ℝ → ℝ) ν := hmem.integrable h1le_2s
  set μ₀ : ℝ := ∫ x, x ∂ν
  have hμ₀_ge1 : 1 ≤ μ₀ := by
    have hconst : (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
    rw [hconst]
    exact integral_mono_ae (integrable_const 1) hint_ν h1
  have hμ₀_pos : 0 < μ₀ := by linarith
  set C : ℝ := max (64 / C₁) (max (1 + 12 * C₂ * μ₀) (K₀ / (2 * C₂) ^ s))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_ge1 : 64 / C₁ ≤ C := le_max_left _ _
  have hC_ge2 : 1 + 12 * C₂ * μ₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge3 : K₀ / (2 * C₂) ^ s ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCinv : C⁻¹ ≤ C₁ / 64 := by
    rw [inv_le_comm₀ hC_pos (by positivity), inv_div]
    exact hC_ge1
  refine ⟨C, hC_pos, ?_⟩
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ (C₁ / 64) * (n : ℝ) ^ (1 - β) := by
    refine (eventually_const_mul_log_pow_le_rpow_mul_log_pow (δ := 64 / C₁)
      (by positivity) (sub_pos.mpr hβ1) 1 0).mono fun n hn ↦ ?_
    rw [Real.rpow_one, Real.rpow_zero, mul_one, div_mul_eq_mul_div, div_le_iff₀ hC₁] at hn
    linarith
  refine (hev_log.and (Filter.eventually_ge_atTop 2)).mono fun n ⟨hlog_bnd, hn2⟩ p hp
    Ωw _ Pw _ W hindep hmap hmeas ↦ ?_
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h1β_ge1 : 1 ≤ (n : ℝ) ^ (1 - β) := Real.one_le_rpow hn1 (sub_nonneg.mpr hβ1.le)
  let μG := SimpleGraph.inhomogeneousRandomMeasure (Fin n) p
  let Enei : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | ∀ u : Fin n, (G.degree u : ℝ) ≤ 2 * C₂ * (n : ℝ) ^ (1 - β)}
  have hEnei_sub : Enei ⊆
      weightedColoringGoodEvent Pw W C (1 - β) ((s : ℝ) * (1 - β) - 1) := by
    intro G hG
    rw [mem_weightedColoringGoodEvent_iff]
    set t : ℝ := 2 * C₂ * (n : ℝ) ^ (1 - β)
    have ht_pos : 0 < t := by positivity
    let B : ℝ := 4 * C₂ * μ₀ * (n : ℝ) ^ (1 - β)
    have hB_nn : 0 ≤ B := by positivity
    let Fwt : Set Ωw :=
      {ωw : Ωw |
        (∀ e ∈ G.edgeSet, 1 ≤ W e ωw) ∧
        ∀ u : Fin n, ∑ v ∈ G.neighborFinset u, W s(u, v) ωw ≤ B}
    have hFwt_sub : Fwt ⊆
        {ωw | (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
          (fun e ↦ W e ωw) : ℝ) ≤ C * (n : ℝ) ^ (1 - β)} := by
      intro ωw ⟨hw1, hwsum⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedColoringNumber_eq_classical G (fun e ↦ W e ωw)]
      have hdet :=
        SimpleGraph.weightedColoringNumber_le_one_add_three_mul_of_sum_le G hB_nn hw1
          (fun v ↦ by simpa [Sym2.eq_swap] using hwsum v)
      have h13B : 1 + 3 * B ≤ C * (n : ℝ) ^ (1 - β) := by
        calc 1 + 3 * B
            = 1 + 12 * C₂ * μ₀ * (n : ℝ) ^ (1 - β) := by dsimp [B]; ring
          _ ≤ (1 + 12 * C₂ * μ₀) * (n : ℝ) ^ (1 - β) := by nlinarith
          _ ≤ C * (n : ℝ) ^ (1 - β) :=
              mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
      exact hdet.trans h13B
    have hzero_ae :
        Pw.real {ωw : Ωw | ¬ ∀ e ∈ G.edgeSet, 1 ≤ W e ωw} = 0 := by
      rw [measureReal_def, ae_iff.mp (ae_all_edgeSet_one_le Pw W hmap hmeas h1 G)]
      simp
    have hnode : ∀ u : Fin n,
        Pw.real {ωw : Ωw | ¬ ∑ v ∈ G.neighborFinset u, W s(u, v) ωw ≤ B} ≤
          (K₀ / (2 * C₂) ^ s) / (n : ℝ) ^ ((s : ℝ) * (1 - β)) := by
      intro u
      let Au : Finset (Sym2 (Fin n)) := G.edgeFinset ∩ SimpleGraph.incidentPairs u
      have hAu_card : (Au.card : ℝ) ≤ t := by
        rw [SimpleGraph.card_edgeFinset_inter_incidentPairs]
        exact hG u
      have hsub_u : {ωw : Ωw | ¬ ∑ v ∈ G.neighborFinset u, W s(u, v) ωw ≤ B} ⊆
          {ωw : Ωw | 2 * t * μ₀ ≤ ∑ e ∈ Au, W e ωw} := by
        intro ωw hω
        simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
        rw [← SimpleGraph.sum_neighborFinset_eq_sum_edgeFinset_inter_incidentPairs]
        have h2t : 2 * t * μ₀ = B := by dsimp [t, B]; ring
        linarith
      have htail_u := hros Pw W hindep hmap hmeas Au ht_pos hAu_card
      have hts_eq : (K₀ / t ^ s) =
          (K₀ / (2 * C₂) ^ s) / (n : ℝ) ^ ((s : ℝ) * (1 - β)) := by
        dsimp [t]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - β)) s, ← Real.rpow_mul hn_pos.le,
          mul_comm (1 - β) (s : ℝ), div_div]
      exact (measureReal_mono hsub_u).trans (htail_u.trans_eq hts_eq)
    have hFwt_compl : Fwtᶜ ⊆
        {ωw : Ωw | ¬ ∀ e ∈ G.edgeSet, 1 ≤ W e ωw} ∪
          ⋃ u : Fin n, {ωw : Ωw | ¬ ∑ v ∈ G.neighborFinset u, W s(u, v) ωw ≤ B} := by
      intro ωw hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, Fwt,
        Set.mem_union, Set.mem_iUnion, exists_prop] at hω ⊢
      rcases hω with h | ⟨u, hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu⟩
    have hFwt_compl_le : Pw.real Fwtᶜ ≤ C / (n : ℝ) ^ ((s : ℝ) * (1 - β) - 1) := by
      have hunion := (measureReal_mono hFwt_compl).trans
        ((measureReal_union_le (μ := Pw) _ _).trans
          (add_le_add_right (measureReal_iUnion_fintype_le (μ := Pw) _) _))
      rw [hzero_ae, zero_add] at hunion
      have hsum_le :
          (∑ u : Fin n, Pw.real {ωw : Ωw | ¬ ∑ v ∈ G.neighborFinset u, W s(u, v) ωw ≤ B}) ≤
            (K₀ / (2 * C₂) ^ s) / (n : ℝ) ^ ((s : ℝ) * (1 - β) - 1) := by
        calc (∑ u : Fin n,
                Pw.real {ωw : Ωw | ¬ ∑ v ∈ G.neighborFinset u, W s(u, v) ωw ≤ B})
            ≤ ∑ _u : Fin n, (K₀ / (2 * C₂) ^ s) / (n : ℝ) ^ ((s : ℝ) * (1 - β)) :=
              Finset.sum_le_sum fun u _ ↦ hnode u
          _ = (n : ℝ) * ((K₀ / (2 * C₂) ^ s) / (n : ℝ) ^ ((s : ℝ) * (1 - β))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (K₀ / (2 * C₂) ^ s) / (n : ℝ) ^ ((s : ℝ) * (1 - β) - 1) := by
              rw [Real.rpow_sub hn_pos, Real.rpow_one]
              field_simp [hn_pos.ne']
      exact hunion.trans (hsum_le.trans
        (div_le_div_of_nonneg_right hC_ge3 (by positivity)))
    have hFwt_ge : 1 - C / (n : ℝ) ^ ((s : ℝ) * (1 - β) - 1) ≤ Pw.real Fwt := by
      have huniv : (1 : ℝ) ≤ Pw.real Fwt + Pw.real Fwtᶜ := by
        simpa [Set.union_compl_self] using measureReal_union_le (μ := Pw) Fwt Fwtᶜ
      linarith
    exact hFwt_ge.trans (measureReal_mono hFwt_sub)
  have hEnei_compl : Eneiᶜ ⊆
      ⋃ u : Fin n,
        {G : SimpleGraph (Fin n) |
          (1 + 1 / 2) * (∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ)) ≤ (G.degree u : ℝ)} := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Enei,
      Set.mem_iUnion] at hG ⊢
    obtain ⟨u, hu⟩ := hG
    refine ⟨u, ?_⟩
    have hsum_eq := sum_incidentPairs_eq_sub_one_mul_vertexAvgEdgeProb p u (by simpa using hn2)
    simp only [Fintype.card_fin] at hsum_eq
    have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hvp_nn : 0 ≤ vertexAvgEdgeProb p u :=
      le_trans (by positivity) (hp u).1
    have hmul_hi : ∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ) ≤ C₂ * (n : ℝ) ^ (1 - β) := by
      rw [hsum_eq]
      calc ((n - 1 : ℕ) : ℝ) * vertexAvgEdgeProb p u
          ≤ (n : ℝ) * (C₂ / (n : ℝ) ^ β) :=
            mul_le_mul hsub_le (hp u).2 hvp_nn hn_pos.le
        _ = C₂ * (n : ℝ) ^ (1 - β) := by
            rw [div_eq_mul_inv, rpow_one_sub_eq_mul_inv hn_pos]; ring
    linarith
  have hnode_deg : ∀ u : Fin n,
      μG.real
          {G : SimpleGraph (Fin n) |
            (1 + 1 / 2) * (∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ)) ≤ (G.degree u : ℝ)} ≤
        Real.exp (-(C₁ / 32) * (n : ℝ) ^ (1 - β)) := by
    intro u
    have hchern := SimpleGraph.inhomogeneousRandomMeasure_real_degree_ge_le p u
      (ε := 1 / 2) (by norm_num) le_rfl
    have hsum_eq := sum_incidentPairs_eq_sub_one_mul_vertexAvgEdgeProb p u (by simpa using hn2)
    simp only [Fintype.card_fin] at hsum_eq
    have hsub_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hmul_lo : (C₁ / 2) * (n : ℝ) ^ (1 - β) ≤
        ∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ) := by
      rw [hsum_eq]
      calc (C₁ / 2) * (n : ℝ) ^ (1 - β)
          = ((n : ℝ) / 2) * (C₁ / (n : ℝ) ^ β) := by
            rw [div_eq_mul_inv, rpow_one_sub_eq_mul_inv hn_pos]; ring
        _ ≤ ((n - 1 : ℕ) : ℝ) * vertexAvgEdgeProb p u :=
            mul_le_mul hsub_ge (hp u).1 (by positivity) (by positivity)
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hEnei_compl_le : μG.real Eneiᶜ ≤ Real.exp (-C⁻¹ * (n : ℝ) ^ (1 - β)) := by
    calc μG.real Eneiᶜ
        ≤ ∑ u : Fin n, μG.real
            {G : SimpleGraph (Fin n) |
              (1 + 1 / 2) * (∑ e ∈ SimpleGraph.incidentPairs u, (p e : ℝ)) ≤
                (G.degree u : ℝ)} :=
          (measureReal_mono hEnei_compl).trans (measureReal_iUnion_fintype_le (μ := μG) _)
      _ ≤ ∑ _u : Fin n, Real.exp (-(C₁ / 32) * (n : ℝ) ^ (1 - β)) :=
          Finset.sum_le_sum fun u _ ↦ hnode_deg u
      _ = (n : ℝ) * Real.exp (-(C₁ / 32) * (n : ℝ) ^ (1 - β)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = Real.exp (Real.log n - (C₁ / 32) * (n : ℝ) ^ (1 - β)) := by
          conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
          rw [← Real.exp_add]
          ring_nf
      _ ≤ Real.exp (-C⁻¹ * (n : ℝ) ^ (1 - β)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [Real.rpow_nonneg hn_pos.le (1 - β)]
  have huniv : (1 : ℝ) ≤ μG.real Enei + μG.real Eneiᶜ := by
    simpa [Set.union_compl_self] using measureReal_union_le (μ := μG) Enei Eneiᶜ
  have hmono := measureReal_mono (μ := μG) hEnei_sub
  linarith

/-- All-`n` stretched-exponential probability bound for the weighted colouring number in the local
vertex-averaged edge-probability regime: there exists a constant `C > 0` independent of `n` such
that `1 - Real.exp (-C⁻¹ * n ^ (1 - β)) ≤ μG.real (weightedColoringGoodEvent ...)` holds for every
`n : ℕ`. -/
theorem randomWeightedColoringNumber_local_bound_forall
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x)
    {C₁ C₂ β : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hsβ : 1 < (s : ℝ) * (1 - β)) :
    ∃ C > 0, ∀ (n : ℕ) (p : Sym2 (Fin n) → unitInterval),
      (∀ u : Fin n, C₁ / (n : ℝ) ^ β ≤ vertexAvgEdgeProb p u ∧
        vertexAvgEdgeProb p u ≤ C₂ / (n : ℝ) ^ β) →
      ∀ {Ωw : Type*} [MeasurableSpace Ωw] (Pw : Measure Ωw) [IsProbabilityMeasure Pw]
        (W : Sym2 (Fin n) → Ωw → ℝ),
        iIndepFun W Pw →
        (∀ e, Measure.map (W e) Pw = ν) →
        (∀ e, AEMeasurable (W e) Pw) →
        1 - Real.exp (-C⁻¹ * (n : ℝ) ^ (1 - β)) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            (weightedColoringGoodEvent Pw W C (1 - β) ((s : ℝ) * (1 - β) - 1)) := by
  obtain ⟨C, hC, hev⟩ :=
    randomWeightedColoringNumber_local_bound hs hmem h1 hC₁ hC₂ hβ0 hβ1 hsβ
  exact weightedColoringGoodEvent_measureReal_all_nat_of_eventually
    (sub_pos.mpr hβ1) (sub_pos.mpr hsβ) hC hev

/-- Specialization of the local vertex-averaged weighted colouring probability bound to the
canonical product probability measure `Measure.pi (fun _ : Sym2 (Fin n) ↦ ν)`. -/
theorem randomWeightedColoringNumber_local_bound_pi
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x)
    {C₁ C₂ β : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hsβ : 1 < (s : ℝ) * (1 - β)) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval),
        (∀ u : Fin n, C₁ / (n : ℝ) ^ β ≤ vertexAvgEdgeProb p u ∧
          vertexAvgEdgeProb p u ≤ C₂ / (n : ℝ) ^ β) →
        1 - Real.exp (-C⁻¹ * (n : ℝ) ^ (1 - β)) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            (weightedColoringGoodEvent
              (Measure.pi (fun _ : Sym2 (Fin n) ↦ ν))
              (fun e (ωw : Sym2 (Fin n) → ℝ) ↦ ωw e)
              C (1 - β) ((s : ℝ) * (1 - β) - 1)) := by
  obtain ⟨C, hC, hev⟩ :=
    randomWeightedColoringNumber_local_bound hs hmem h1 hC₁ hC₂ hβ0 hβ1 hsβ
  refine ⟨C, hC, hev.mono fun n hn p hp ↦ hn p hp (Measure.pi (fun _ : Sym2 (Fin n) ↦ ν))
    (fun e ωw ↦ ωw e)
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Sym2 (Fin n) ↦ ν) fun _ ↦ aemeasurable_id)
    (fun e ↦ (measurePreserving_eval (fun _ : Sym2 (Fin n) ↦ ν) e).map_eq)
    (fun e ↦ (measurable_pi_apply e).aemeasurable)⟩

end LocalBound

/-! ### 3. Global Averaged Edge-Probability Regime -/

section GlobalBound

/-- Asymptotic stretched-exponential probability bound for the weighted colouring number in the
global averaged edge-probability regime: if $C_1 n^{-\beta} \le p_{\mathrm{av}} \le C_2 n^{-\beta}$
with $2 / s < \beta < 1$, $0 < \gamma < \beta / 2 - 1 / s$, and the i.i.d. edge weights
$W(e) \ge 1$ have finite $2s$-th moment, then for all sufficiently large $n$, the good event
$E_{\mathrm{good}}(D, 1 - \gamma, \beta)$ occurs with probability at least
$1 - \exp(-D^{-1} n^{2 - \beta})$. -/
theorem randomWeightedColoringNumber_global_bound
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x)
    {C₁ C₂ β γ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ_low : 2 / (s : ℝ) < β) (hβ_high : β < 1)
    (_hγ0 : 0 < γ) (hγ_high : γ < β / 2 - 1 / (s : ℝ)) :
    ∃ D > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval),
        (C₁ / (n : ℝ) ^ β ≤ graphAvgEdgeProb p ∧
          graphAvgEdgeProb p ≤ C₂ / (n : ℝ) ^ β) →
        ∀ {Ωw : Type*} [MeasurableSpace Ωw] (Pw : Measure Ωw) [IsProbabilityMeasure Pw]
          (W : Sym2 (Fin n) → Ωw → ℝ),
          iIndepFun W Pw →
          (∀ e, Measure.map (W e) Pw = ν) →
          (∀ e, AEMeasurable (W e) Pw) →
          1 - Real.exp (-D⁻¹ * (n : ℝ) ^ (2 - β)) ≤
            (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
              (weightedColoringGoodEvent Pw W D (1 - γ) β) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ0 : 0 < β := lt_trans (by positivity) hβ_low
  have h2le_2s : (2 : ℝ≥0∞) ≤ (2 * s : ℝ≥0∞) :=
    le_mul_of_one_le_right' (by exact_mod_cast hs)
  have hsle_2s : (s : ℝ≥0∞) ≤ (2 * s : ℝ≥0∞) :=
    mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ≥0∞) ≤ 2) bot_le |>.trans_eq' (one_mul _)
  have hmem2 : MemLp (id : ℝ → ℝ) 2 ν := hmem.mono_exponent h2le_2s
  have hmems : MemLp (id : ℝ → ℝ) (s : ℝ≥0∞) ν := hmem.mono_exponent hsle_2s
  have hint_ν : Integrable (id : ℝ → ℝ) ν := hmem2.integrable one_le_two
  have hint_pow : Integrable (fun x : ℝ ↦ x ^ s) ν :=
    (ProbabilityTheory.memLp_natCast_iff_integrable_pow (by omega)
      (h1.mono fun _ hx ↦ le_trans zero_le_one hx)).mp hmems
  set μ₀ : ℝ := ∫ x, x ∂ν
  have hμ₀_ge1 : 1 ≤ μ₀ := by
    have hconst : (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
    rw [hconst]
    exact integral_mono_ae (integrable_const 1) hint_ν h1
  have hμ₀_pos : 0 < μ₀ := by linarith
  set V₀ : ℝ := variance (id : ℝ → ℝ) ν
  have hV₀_nn : 0 ≤ V₀ := variance_nonneg _ _
  set Ms : ℝ := ∫ x, x ^ s ∂ν
  have hMs_nn : 0 ≤ Ms :=
    integral_nonneg_of_ae (h1.mono fun x hx ↦ pow_nonneg (le_trans zero_le_one hx) s)
  set δ : ℝ := min ((1 - β) / 2) ((s : ℝ) * (β / 2 - 1 / (s : ℝ) - γ))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (half_pos (sub_pos.mpr hβ_high)) (mul_pos hs_pos (by linarith))
  have hδ_le1 : δ ≤ (1 - β) / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (s : ℝ) * (β / 2 - 1 / (s : ℝ) - γ) := min_le_right _ _
  have hexp_le : (2 + δ) / (2 * (s : ℝ)) + (1 - β / 2) ≤ 1 - γ := by
    have h1 : δ / (2 * (s : ℝ)) ≤ (β / 2 - 1 / (s : ℝ) - γ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (2 + δ) / (2 * (s : ℝ)) = 1 / (s : ℝ) + δ / (2 * (s : ℝ)) := by
      field_simp [hs_pos.ne']
    linarith
  set D : ℝ := max (128 / C₁)
    (max (4 * Real.sqrt (6 * C₂ * μ₀))
      ((V₀ / μ₀ ^ 2) / (C₁ / 8) + (3 / 2) * C₂ * Ms))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hD_ge1 : 128 / C₁ ≤ D := le_max_left _ _
  have hD_ge2 : 4 * Real.sqrt (6 * C₂ * μ₀) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD_ge3 : (V₀ / μ₀ ^ 2) / (C₁ / 8) + (3 / 2) * C₂ * Ms ≤ D :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hDinv : D⁻¹ ≤ C₁ / 128 := by
    rw [inv_le_comm₀ hD_pos (by positivity), inv_div]
    exact hD_ge1
  refine ⟨D, hD_pos, ?_⟩
  have hev_edge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (C₁ / 8) * (n : ℝ) ^ (2 - β) := by
    have ht := (tendsto_rpow_atTop (by linarith : 0 < 2 - β)).comp tendsto_natCast_atTop_atTop
    refine (ht.eventually (Filter.eventually_ge_atTop (8 / C₁))).mono fun n hn ↦ ?_
    rw [div_le_iff₀ hC₁] at hn
    dsimp [Function.comp] at hn
    linarith
  have hev_two : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log 2 ≤ (C₁ / 128) * (n : ℝ) ^ (2 - β) := by
    have ht := (tendsto_rpow_atTop (by linarith : 0 < 2 - β)).comp tendsto_natCast_atTop_atTop
    refine (ht.eventually (Filter.eventually_ge_atTop (128 * Real.log 2 / C₁))).mono fun n hn ↦ ?_
    rw [div_le_iff₀ hC₁] at hn
    dsimp [Function.comp] at hn
    linarith
  refine (hev_edge.and (hev_two.and (Filter.eventually_ge_atTop 4))).mono
    fun n ⟨hedge1, htwo, hn4⟩ p hp Ωw _ Pw _ W hindep hmap hmeas ↦ ?_
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h2β_pos : 0 < 2 - β := by linarith
  have hβ_le_2β : β ≤ 2 - β := by linarith
  have hnβ_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 - β) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hβ_le_2β
  have hnβ_le_δ : (n : ℝ) ^ β ≤ (n : ℝ) ^ (β + δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right hδ_pos.le)
  let μG := SimpleGraph.inhomogeneousRandomMeasure (Fin n) p
  set μE : ℝ := ∑ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n), (p e : ℝ)
  have hμE_eq : μE = ((n.choose 2 : ℕ) : ℝ) * graphAvgEdgeProb p := by
    simpa [μE, Fintype.card_fin] using
      sum_nonDiagSym2Finset_eq_choose_mul_graphAvgEdgeProb p
        (by simp only [Fintype.card_fin]; omega)
  have hch_lo : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := card_choose_two_ge_quarter_sq (by omega)
  have hch_hi : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := card_choose_two_le_sq n
  have hμE_lo : (C₁ / 4) * (n : ℝ) ^ (2 - β) ≤ μE := by
    rw [hμE_eq]
    have hmul := mul_le_mul hch_lo hp.1 (by positivity) (by positivity)
    have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-β) = (n : ℝ) ^ (2 - β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos, sub_eq_add_neg]
      norm_num
    calc (C₁ / 4) * (n : ℝ) ^ (2 - β)
        = (C₁ / 4) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-β)) := by rw [hpow]
      _ = ((n : ℝ) ^ 2 / 4) * (C₁ / (n : ℝ) ^ β) := by
          rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
      _ ≤ ((n.choose 2 : ℕ) : ℝ) * graphAvgEdgeProb p := hmul
  have hμE_hi : μE ≤ C₂ * (n : ℝ) ^ (2 - β) := by
    rw [hμE_eq]
    have hgp_nn : 0 ≤ graphAvgEdgeProb p := le_trans (by positivity) hp.1
    have hmul := mul_le_mul hch_hi hp.2 hgp_nn (by positivity)
    have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-β) = (n : ℝ) ^ (2 - β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos, sub_eq_add_neg]
      norm_num
    calc ((n.choose 2 : ℕ) : ℝ) * graphAvgEdgeProb p
        ≤ (n : ℝ) ^ 2 * (C₂ / (n : ℝ) ^ β) := hmul
      _ = (n : ℝ) ^ 2 * (C₂ * ((n : ℝ) ^ β)⁻¹) := by rw [div_eq_mul_inv]
      _ = C₂ * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-β)) := by rw [← Real.rpow_neg hn_pos.le]; ring
      _ = C₂ * (n : ℝ) ^ (2 - β) := by rw [hpow]
  let Eedge : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      |(G.edgeFinset.card : ℝ) - μE| < (1 / 2) * μE}
  have hEedge_sub : Eedge ⊆ weightedColoringGoodEvent Pw W D (1 - γ) β := by
    intro G hG
    rw [mem_weightedColoringGoodEvent_iff]
    simp only [Set.mem_ofPred_eq, Eedge, abs_lt] at hG
    set q : ℕ := G.edgeFinset.card
    have hq_lo : (C₁ / 8) * (n : ℝ) ^ (2 - β) ≤ (q : ℝ) := by linarith
    have hq_hi : (q : ℝ) ≤ (3 / 2) * C₂ * (n : ℝ) ^ (2 - β) := by linarith
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := hedge1.trans hq_lo
    have hq_pos : 0 < (q : ℝ) := by linarith
    have hq_ne : G.edgeFinset.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp hq_pos)
    set K : ℝ := (n : ℝ) ^ ((2 + δ) / (s : ℝ))
    have hK_pos : 0 < K := Real.rpow_pos_of_pos hn_pos _
    let Fwt : Set Ωw :=
      {ωw : Ωw |
        (∀ e ∈ G.edgeSet, 1 ≤ W e ωw) ∧
        (∑ e ∈ G.edgeFinset, W e ωw < 2 * (q : ℝ) * μ₀) ∧
        (∀ e ∈ G.edgeFinset, W e ωw < K)}
    have hFwt_sub : Fwt ⊆
        {ωw | (@SimpleGraph.weightedColoringNumber (Fin n) _ G (Classical.decRel G.Adj)
          (fun e ↦ W e ωw) : ℝ) ≤ D * (n : ℝ) ^ (1 - γ)} := by
      intro ωw ⟨hw1, hwsum, hwK⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [weightedColoringNumber_eq_classical G (fun e ↦ W e ωw)]
      have hw_bnd : ∀ e ∈ G.edgeSet, 1 ≤ W e ωw ∧ W e ωw ≤ K := fun e he ↦
        ⟨hw1 e he, (hwK e (G.mem_edgeFinset.mpr he)).le⟩
      have hdet := SimpleGraph.weightedColoringNumber_le_four_mul_sqrt_two_mul_sum G hw_bnd
      have hrad : 2 * K * ∑ e ∈ G.edgeFinset, W e ωw ≤
          6 * C₂ * μ₀ * ((n : ℝ) ^ (1 - γ)) ^ 2 := by
        have hsum_le : ∑ e ∈ G.edgeFinset, W e ωw ≤
            2 * ((3 / 2) * C₂ * (n : ℝ) ^ (2 - β)) * μ₀ := by
          have : 2 * (q : ℝ) * μ₀ ≤ 2 * ((3 / 2) * C₂ * (n : ℝ) ^ (2 - β)) * μ₀ := by
            nlinarith
          linarith
        have h1 : 2 * K * ∑ e ∈ G.edgeFinset, W e ωw ≤
            2 * K * (2 * ((3 / 2) * C₂ * (n : ℝ) ^ (2 - β)) * μ₀) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have hpow_prod : K * (n : ℝ) ^ (2 - β) ≤ ((n : ℝ) ^ (1 - γ)) ^ 2 := by
          dsimp [K]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast ((n : ℝ) ^ (1 - γ)) 2,
            ← Real.rpow_mul hn_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have h2a : (2 + δ) / (s : ℝ) = 2 * ((2 + δ) / (2 * (s : ℝ))) := by ring
          have h2b : 2 - β = 2 * (1 - β / 2) := by ring
          linarith
        calc 2 * K * ∑ e ∈ G.edgeFinset, W e ωw
            ≤ 6 * C₂ * μ₀ * (K * (n : ℝ) ^ (2 - β)) := by linarith
          _ ≤ 6 * C₂ * μ₀ * ((n : ℝ) ^ (1 - γ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_prod (by positivity)
      have hsqrt_le : 4 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, W e ωw) ≤
          D * (n : ℝ) ^ (1 - γ) := by
        calc 4 * Real.sqrt (2 * K * ∑ e ∈ G.edgeFinset, W e ωw)
            ≤ 4 * Real.sqrt (6 * C₂ * μ₀ * ((n : ℝ) ^ (1 - γ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
          _ = (4 * Real.sqrt (6 * C₂ * μ₀)) * (n : ℝ) ^ (1 - γ) := by
              rw [Real.sqrt_mul (by positivity),
                Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
              ring
          _ ≤ D * (n : ℝ) ^ (1 - γ) :=
              mul_le_mul_of_nonneg_right hD_ge2 (Real.rpow_nonneg hn_pos.le _)
      exact hdet.trans hsqrt_le
    have hzero_ae : Pw.real {ωw : Ωw | ¬ ∀ e ∈ G.edgeSet, 1 ≤ W e ωw} = 0 := by
      rw [measureReal_def, ae_iff.mp (ae_all_edgeSet_one_le Pw W hmap hmeas h1 G)]
      simp
    have hsum_tail :
        Pw.real {ωw : Ωw | ¬ ∑ e ∈ G.edgeFinset, W e ωw < 2 * (q : ℝ) * μ₀} ≤
          ((V₀ / μ₀ ^ 2) / (C₁ / 8)) / (n : ℝ) ^ β := by
      simp only [not_lt]
      have hcheb :
          Pw.real {ωw : Ωw | 2 * (q : ℝ) * μ₀ ≤ ∑ e ∈ G.edgeFinset, W e ωw} ≤
            (V₀ / μ₀ ^ 2) / (q : ℝ) :=
        ProbabilityTheory.measureReal_sum_ge_two_mul_le_variance_div
          hindep hmap hmeas hmem2 h1 hq_ne
      calc Pw.real {ωw : Ωw | 2 * (q : ℝ) * μ₀ ≤ ∑ e ∈ G.edgeFinset, W e ωw}
          ≤ (V₀ / μ₀ ^ 2) / (q : ℝ) := hcheb
        _ ≤ (V₀ / μ₀ ^ 2) / ((C₁ / 8) * (n : ℝ) ^ (2 - β)) :=
            div_le_div_of_nonneg_left (div_nonneg hV₀_nn (sq_nonneg μ₀)) (by positivity) hq_lo
        _ = ((V₀ / μ₀ ^ 2) / (C₁ / 8)) / (n : ℝ) ^ (2 - β) := by ring
        _ ≤ ((V₀ / μ₀ ^ 2) / (C₁ / 8)) / (n : ℝ) ^ β :=
            div_le_div_of_nonneg_left
              (div_nonneg (div_nonneg hV₀_nn (sq_nonneg μ₀)) (by positivity))
              (Real.rpow_pos_of_pos hn_pos β) hnβ_le
    have hmax_tail :
        Pw.real {ωw : Ωw | ¬ ∀ e ∈ G.edgeFinset, W e ωw < K} ≤
          ((3 / 2) * C₂ * Ms) / (n : ℝ) ^ β := by
      have hset_eq : {ωw : Ωw | ¬ ∀ e ∈ G.edgeFinset, W e ωw < K} =
          {ωw : Ωw | ∃ e ∈ G.edgeFinset, K ≤ W e ωw} := by
        ext ωw; simp
      rw [hset_eq]
      have hmarkov :
          Pw.real {ωw : Ωw | ∃ e ∈ G.edgeFinset, K ≤ W e ωw} ≤
            (q : ℝ) * Ms / K ^ s :=
        ProbabilityTheory.measureReal_exists_ge_le_card_mul_div_pow
          hmap hmeas hs hmems (h1.mono fun _ hx ↦ le_trans zero_le_one hx) G.edgeFinset hK_pos
      have hKs : K ^ s = (n : ℝ) ^ (2 + δ) := by
        dsimp [K]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          div_mul_cancel₀ _ hs_pos.ne']
      rw [hKs] at hmarkov
      calc Pw.real {ωw : Ωw | ∃ e ∈ G.edgeFinset, K ≤ W e ωw}
          ≤ (q : ℝ) * Ms / (n : ℝ) ^ (2 + δ) := hmarkov
        _ ≤ ((3 / 2) * C₂ * (n : ℝ) ^ (2 - β)) * Ms / (n : ℝ) ^ (2 + δ) := by
            gcongr
        _ = ((3 / 2) * C₂ * Ms) / (n : ℝ) ^ (β + δ) := by
            have hpow_div : (n : ℝ) ^ (2 - β) / (n : ℝ) ^ (2 + δ) =
                ((n : ℝ) ^ (β + δ))⁻¹ := by
              rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
              congr 1; ring
            calc ((3 / 2) * C₂ * (n : ℝ) ^ (2 - β)) * Ms / (n : ℝ) ^ (2 + δ)
                = ((3 / 2) * C₂ * Ms) * ((n : ℝ) ^ (2 - β) / (n : ℝ) ^ (2 + δ)) := by ring
              _ = ((3 / 2) * C₂ * Ms) * ((n : ℝ) ^ (β + δ))⁻¹ := by rw [hpow_div]
              _ = ((3 / 2) * C₂ * Ms) / (n : ℝ) ^ (β + δ) := by rw [← div_eq_mul_inv]
        _ ≤ ((3 / 2) * C₂ * Ms) / (n : ℝ) ^ β :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos β) hnβ_le_δ
    have hFwt_compl : Fwtᶜ ⊆
        {ωw : Ωw | ¬ ∀ e ∈ G.edgeSet, 1 ≤ W e ωw} ∪
          ({ωw : Ωw | ¬ ∑ e ∈ G.edgeFinset, W e ωw < 2 * (q : ℝ) * μ₀} ∪
            {ωw : Ωw | ¬ ∀ e ∈ G.edgeFinset, W e ωw < K}) := by
      intro ωw hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Fwt, Set.mem_union] at hω ⊢
      rcases hω with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hFwt_compl_le : Pw.real Fwtᶜ ≤ D / (n : ℝ) ^ β := by
      have hunion1 := (measureReal_mono hFwt_compl).trans (measureReal_union_le (μ := Pw) _ _)
      have hunion2 := measureReal_union_le (μ := Pw)
        {ωw : Ωw | ¬ ∑ e ∈ G.edgeFinset, W e ωw < 2 * (q : ℝ) * μ₀}
        {ωw : Ωw | ¬ ∀ e ∈ G.edgeFinset, W e ωw < K}
      rw [hzero_ae, zero_add] at hunion1
      have htot : Pw.real Fwtᶜ ≤
          (((V₀ / μ₀ ^ 2) / (C₁ / 8)) + (3 / 2) * C₂ * Ms) / (n : ℝ) ^ β := by
        rw [add_div]
        linarith
      exact htot.trans (div_le_div_of_nonneg_right hD_ge3 (by positivity))
    have hFwt_ge : 1 - D / (n : ℝ) ^ β ≤ Pw.real Fwt := by
      have huniv : (1 : ℝ) ≤ Pw.real Fwt + Pw.real Fwtᶜ := by
        simpa [Set.union_compl_self] using measureReal_union_le (μ := Pw) Fwt Fwtᶜ
      linarith
    exact hFwt_ge.trans (measureReal_mono hFwt_sub)
  have hEedge_compl_le : μG.real Eedgeᶜ ≤ Real.exp (-D⁻¹ * (n : ℝ) ^ (2 - β)) := by
    have heq : Eedgeᶜ =
        {G : SimpleGraph (Fin n) | (1 / 2) * μE ≤ |(G.edgeFinset.card : ℝ) - μE|} := by
      ext G
      simp [Eedge, not_lt]
    rw [heq]
    have hchern := SimpleGraph.inhomogeneousRandomMeasure_real_card_edgeFinset_abs_sub_ge_le p
      (ε := 1 / 2) (by norm_num) le_rfl
    have h2_eq : (2 : ℝ) * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μE) =
        Real.exp (Real.log 2 - (1 / 16) * μE) := by
      rw [show -((1 / 2 : ℝ) ^ 2 / 4) * μE = -(1 / 16) * μE by ring]
      conv_lhs => arg 1; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.exp_add]
      ring_nf
    have hrate : Real.log 2 - (1 / 16) * μE ≤ -D⁻¹ * (n : ℝ) ^ (2 - β) := by
      have h1 : (C₁ / 64) * (n : ℝ) ^ (2 - β) ≤ (1 / 16) * μE := by linarith [hμE_lo]
      have h2 : D⁻¹ * (n : ℝ) ^ (2 - β) ≤ (C₁ / 128) * (n : ℝ) ^ (2 - β) :=
        mul_le_mul_of_nonneg_right hDinv (Real.rpow_nonneg hn_pos.le _)
      have h3 : (C₁ / 64) * (n : ℝ) ^ (2 - β) =
          (C₁ / 128) * (n : ℝ) ^ (2 - β) + (C₁ / 128) * (n : ℝ) ^ (2 - β) := by ring
      linarith
    exact hchern.trans (h2_eq ▸ Real.exp_le_exp.mpr hrate)
  have huniv : (1 : ℝ) ≤ μG.real Eedge + μG.real Eedgeᶜ := by
    simpa [Set.union_compl_self] using measureReal_union_le (μ := μG) Eedge Eedgeᶜ
  have hmono := measureReal_mono (μ := μG) hEedge_sub
  linarith

/-- All-`n` stretched-exponential probability bound for the weighted colouring number in the
global averaged edge-probability regime: there exists a constant `D > 0` independent of `n` such
that `1 - Real.exp (-D⁻¹ * n ^ (2 - β)) ≤ μG.real (weightedColoringGoodEvent ...)` holds for every
`n : ℕ`. -/
theorem randomWeightedColoringNumber_global_bound_forall
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x)
    {C₁ C₂ β γ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ_low : 2 / (s : ℝ) < β) (hβ_high : β < 1)
    (hγ0 : 0 < γ) (hγ_high : γ < β / 2 - 1 / (s : ℝ)) :
    ∃ D > 0, ∀ (n : ℕ) (p : Sym2 (Fin n) → unitInterval),
      (C₁ / (n : ℝ) ^ β ≤ graphAvgEdgeProb p ∧
        graphAvgEdgeProb p ≤ C₂ / (n : ℝ) ^ β) →
      ∀ {Ωw : Type*} [MeasurableSpace Ωw] (Pw : Measure Ωw) [IsProbabilityMeasure Pw]
        (W : Sym2 (Fin n) → Ωw → ℝ),
        iIndepFun W Pw →
        (∀ e, Measure.map (W e) Pw = ν) →
        (∀ e, AEMeasurable (W e) Pw) →
        1 - Real.exp (-D⁻¹ * (n : ℝ) ^ (2 - β)) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            (weightedColoringGoodEvent Pw W D (1 - γ) β) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ0 : 0 < β := lt_trans (by positivity) hβ_low
  have hγ_lt1 : γ < 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have : 0 < 1 / (s : ℝ) := one_div_pos.mpr hs_pos
    linarith
  obtain ⟨D, hD, hev⟩ :=
    randomWeightedColoringNumber_global_bound hs hmem h1 hC₁ hC₂ hβ_low hβ_high hγ0 hγ_high
  exact weightedColoringGoodEvent_measureReal_all_nat_of_eventually
    (sub_pos.mpr hγ_lt1) hβ0 hD hev

/-- Specialization of the global averaged weighted colouring probability bound to the canonical
product probability measure `Measure.pi (fun _ : Sym2 (Fin n) ↦ ν)`. -/
theorem randomWeightedColoringNumber_global_bound_pi
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x)
    {C₁ C₂ β γ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hβ_low : 2 / (s : ℝ) < β) (hβ_high : β < 1)
    (hγ0 : 0 < γ) (hγ_high : γ < β / 2 - 1 / (s : ℝ)) :
    ∃ D > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (p : Sym2 (Fin n) → unitInterval),
        (C₁ / (n : ℝ) ^ β ≤ graphAvgEdgeProb p ∧
          graphAvgEdgeProb p ≤ C₂ / (n : ℝ) ^ β) →
        1 - Real.exp (-D⁻¹ * (n : ℝ) ^ (2 - β)) ≤
          (SimpleGraph.inhomogeneousRandomMeasure (Fin n) p).real
            (weightedColoringGoodEvent
              (Measure.pi (fun _ : Sym2 (Fin n) ↦ ν))
              (fun e (ωw : Sym2 (Fin n) → ℝ) ↦ ωw e)
              D (1 - γ) β) := by
  obtain ⟨D, hD, hev⟩ :=
    randomWeightedColoringNumber_global_bound hs hmem h1 hC₁ hC₂ hβ_low hβ_high hγ0 hγ_high
  refine ⟨D, hD, hev.mono fun n hn p hp ↦ hn p hp (Measure.pi (fun _ : Sym2 (Fin n) ↦ ν))
    (fun e ωw ↦ ωw e)
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Sym2 (Fin n) ↦ ν) fun _ ↦ aemeasurable_id)
    (fun e ↦ (measurePreserving_eval (fun _ : Sym2 (Fin n) ↦ ν) e).map_eq)
    (fun e ↦ (measurable_pi_apply e).aemeasurable)⟩

end GlobalBound

end Papers.arxiv_2301_05385
