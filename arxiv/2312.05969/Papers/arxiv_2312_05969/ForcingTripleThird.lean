module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.ForcingTripleThirdBounds

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.5: Third Forcing Triple

This module formalizes Lemma 4.5 of Nikola Spasić, "A note on
forcing triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean axioms.

## Main declarations

- **Lemma 4.5 ($\mathcal{H}_3(T) = \{T, T', \mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')\}$ is
  forcing)**:
  `isForcingSet_tripleThird_of_iso`, `isForcingSet_tripleThird`, `isForcingIsoSet_tripleThird`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 4: Lemma 4.5 (`isForcingSet_tripleThird`).

## Formalization Notes

None in the section formalized by this module.
-/

public section
noncomputable section

open Asymptotics Filter
open scoped Finset Topology

namespace Papers.arxiv_2312_05969

/-! ### Lemma 4.5: Third Forcing Triple $\mathcal{H}_3(T)$ -/

section TripleThird

private lemma tripleThird_edge_lower {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds (p ^ edgeCount T)))
    (htp : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (edgeCount T + 1))))
    (ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (4 * edgeCount T + 4 + 4 * Fintype.card V)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      p - ε ≤ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) := by
  classical
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  intro ε hε
  have hcont : ContinuousAt
      (fun t : ℝ ↦ (1 - (t ^ 2 / ((1 - t) * p ^ M) + t)) * (1 - t ^ 2) * p) 0 := by
    refine ContinuousAt.mul (ContinuousAt.mul (continuousAt_const.sub ?_)
      (continuousAt_const.sub (continuousAt_id.pow 2))) continuousAt_const
    refine ContinuousAt.add (ContinuousAt.div (continuousAt_id.pow 2)
      ((continuousAt_const.sub continuousAt_id).mul continuousAt_const) ?_) continuousAt_id
    simpa using (pow_pos hp.1 M).ne'
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ₂ : ℝ := min (r / 2) (1 / 4)
  have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by norm_num)
  have hδ₂_lt_1 : δ₂ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₂_lt_r : δ₂ < r := (min_le_left _ _).trans_lt (by linarith)
  let δ₁ : ℝ := δ₂ ^ 2
  have hδ₁_pos : 0 < δ₁ := sq_pos_of_pos hδ₂_pos
  have hδ₁_lt_1 : δ₁ < 1 := by dsimp only [δ₁]; nlinarith
  let η_B : ℝ := δ₁ / ((1 - δ₂) * p ^ M) + δ₂
  have hlim_ge : p - ε ≤ (1 - η_B) * (1 - δ₁) * p := by
    have hd := hr_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ₂_pos]; exact hδ₂_lt_r)
    rw [Real.dist_eq, abs_lt] at hd
    have hval : (1 - (0 ^ 2 / ((1 - (0 : ℝ)) * p ^ M) + 0)) * (1 - (0 : ℝ) ^ 2) * p = p := by
      simp
    rw [hval] at hd
    dsimp only [η_B, δ₁]
    linarith
  filter_upwards [tripleThird_bad_card_bound T v₀ hp ht htp ht3 hδ₁_pos hδ₂_pos hδ₂_lt_1] with
      n ⟨hn_pos, hB_card⟩
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let B_e : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦
    δ₁ * (p * (n : ℝ)) ≤ |((G n).degree x : ℝ) - p * (n : ℝ)|)
  let B_T : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦
    δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤
      |(rootedHomCount T v₀ (G n) x : ℝ) - p ^ M * (n : ℝ) ^ (N - 1)|)
  have hBe_card : (B_e.card : ℝ) ≤ η_B * (n : ℝ) := by
    have hle : (B_e.card : ℝ) ≤ ((B_e ∪ B_T).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card Finset.subset_union_left
    have hB_eq :
        ({x : Fin n | δ₁ * (p * (n : ℝ)) ≤
            |(Nat.card ((G n).neighborSet x) : ℝ) - p * (n : ℝ)|} ∪
          {x : Fin n | δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤
            |(rootedHomCount T v₀ (G n) x : ℝ) -
              p ^ M * (n : ℝ) ^ (N - 1)|}) = ↑(B_e ∪ B_T) := by
      ext x
      have hdeg : Nat.card ((G n).neighborSet x) = (G n).degree x :=
        Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree (G n) x)
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdeg]
      simp [B_e, B_T]
    rw [hB_eq, Set.ncard_coe_finset] at hB_card
    exact hle.trans hB_card
  have hgood_card : (1 - η_B) * (n : ℝ) ≤ ((Finset.univ \ B_e).card : ℝ) := by
    have hsub : (Finset.univ \ B_e).card + B_e.card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B_e)]
      have hle : B_e.card ≤ n := (Finset.card_le_univ B_e).trans_eq (Fintype.card_fin n)
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hcast : ((Finset.univ \ B_e).card : ℝ) + (B_e.card : ℝ) = n := by exact_mod_cast hsub
    linarith
  have hdeg_ge : ∀ x ∈ Finset.univ \ B_e, (1 - δ₁) * p * (n : ℝ) ≤ ((G n).degree x : ℝ) := by
    intro x hx
    have hnot : ¬ δ₁ * (p * (n : ℝ)) ≤ |((G n).degree x : ℝ) - p * (n : ℝ)| := fun h ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have := (abs_lt.mp (lt_of_not_ge hnot)).1
    linarith
  have hsum_deg : (1 - η_B) * (1 - δ₁) * p * (n : ℝ) ^ 2 ≤
      (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ) := by
    have h1 : ((Finset.univ \ B_e).card : ℝ) * ((1 - δ₁) * p * (n : ℝ)) ≤
        ∑ x ∈ Finset.univ \ B_e, ((G n).degree x : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hdeg_ge
    have h2 : ∑ x ∈ Finset.univ \ B_e, ((G n).degree x : ℝ) ≤
        (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ) := by
      rw [card_top_fin_two_hom_eq_sum_degree]
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have h3 : (1 - η_B) * (n : ℝ) * ((1 - δ₁) * p * (n : ℝ)) ≤
        ((Finset.univ \ B_e).card : ℝ) * ((1 - δ₁) * p * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hgood_card
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁_lt_1.le) hp.1.le) hn_real.le)
    calc (1 - η_B) * (1 - δ₁) * p * (n : ℝ) ^ 2
        = (1 - η_B) * (n : ℝ) * ((1 - δ₁) * p * (n : ℝ)) := by ring
      _ ≤ ((Finset.univ \ B_e).card : ℝ) * ((1 - δ₁) * p * (n : ℝ)) := h3
      _ ≤ (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ) := h1.trans h2
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
    le_div_iff₀ (pow_pos hn_real 2)]
  exact (mul_le_mul_of_nonneg_right hlim_ge (sq_nonneg _)).trans hsum_deg

private lemma tripleThird_cycleFour_upper {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds (p ^ edgeCount T)))
    (htp : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (edgeCount T + 1))))
    (ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (4 * edgeCount T + 4 + 4 * Fintype.card V)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) (G n) ≤ p ^ 4 + ε := by
  classical
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv_3 :
      Fintype.card (DoubleOverVert ({1, 2} : Finset ℕ) (attachTwo (doubleOver ({0} : Finset ℕ)
        (attachLeaves N (ofRooted T v₀))))) = 8 * N := by
    have h := (params_graphTripleThreeThird T v₀).1
    rwa [vertexCount_eq_card, vertexCount_eq_card] at h
  intro ε hε
  have hcont : ContinuousAt
      (fun t : ℝ ↦ p ^ 4 / ((1 - t ^ 2) ^ (4 * N) * (1 - t) ^ 4) +
        2 * (t ^ 2 / ((1 - t) * p ^ M) + t)) 0 := by
    refine ContinuousAt.add ?_ ?_
    · refine ContinuousAt.div continuousAt_const
        (((continuousAt_const.sub (continuousAt_id.pow 2)).pow (4 * N)).mul
          ((continuousAt_const.sub continuousAt_id).pow 4)) (by norm_num)
    · refine ContinuousAt.mul continuousAt_const (ContinuousAt.add ?_ continuousAt_id)
      refine ContinuousAt.div (continuousAt_id.pow 2)
        ((continuousAt_const.sub continuousAt_id).mul continuousAt_const) ?_
      simpa using (pow_pos hp.1 M).ne'
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ₂ : ℝ := min (r / 2) (1 / 4)
  have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by norm_num)
  have hδ₂_lt_1 : δ₂ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₂_lt_r : δ₂ < r := (min_le_left _ _).trans_lt (by linarith)
  let δ₁ : ℝ := δ₂ ^ 2
  have hδ₁_pos : 0 < δ₁ := sq_pos_of_pos hδ₂_pos
  have hδ₁_lt_1 : δ₁ < 1 := by dsimp only [δ₁]; nlinarith
  let η_B : ℝ := δ₁ / ((1 - δ₂) * p ^ M) + δ₂
  let c_den : ℝ := (1 - δ₁) ^ (4 * N) * (1 - δ₂) ^ 4 * p ^ (4 * M + 4 * N)
  have hc_den_pos : 0 < c_den :=
    mul_pos (mul_pos (pow_pos (sub_pos.mpr hδ₁_lt_1) _) (pow_pos (sub_pos.mpr hδ₂_lt_1) 4))
      (pow_pos hp.1 _)
  let c_12 : ℝ := (1 - δ₁) ^ (4 * N) * (1 - δ₂) ^ 4
  have hlim_lt : p ^ 4 / c_12 + 2 * η_B < p ^ 4 + ε := by
    have hd := hr_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ₂_pos]; exact hδ₂_lt_r)
    rw [Real.dist_eq, abs_lt] at hd
    have hval : p ^ 4 / ((1 - (0 : ℝ) ^ 2) ^ (4 * N) * (1 - 0) ^ 4) +
        2 * ((0 : ℝ) ^ 2 / ((1 - 0) * p ^ M) + 0) = p ^ 4 := by simp
    rw [hval] at hd
    dsimp only [c_12, η_B, δ₁]
    linarith
  let η : ℝ := (p ^ 4 + ε - (p ^ 4 / c_12 + 2 * η_B)) * c_den
  have hη_pos : 0 < η := mul_pos (sub_pos.mpr hlim_lt) hc_den_pos
  have ht3_high : ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n) ≤
        p ^ (4 * M + 4 + 4 * N) + η :=
    (ht3.eventually (gt_mem_nhds
      (by linarith : p ^ (4 * M + 4 + 4 * N) < p ^ (4 * M + 4 + 4 * N) + η))).mono
      fun _ h ↦ h.le
  filter_upwards [tripleThird_bad_card_bound T v₀ hp ht htp ht3 hδ₁_pos hδ₂_pos hδ₂_lt_1,
      ht3_high] with n ⟨hn_pos, hB_card⟩ h3_n
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let B_e : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦
    δ₁ * (p * (n : ℝ)) ≤ |((G n).degree x : ℝ) - p * (n : ℝ)|)
  let b : Fin n → ℝ := fun x ↦ (rootedHomCount T v₀ (G n) x : ℝ)
  let B_T : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦
    δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤ |b x - p ^ M * (n : ℝ) ^ (N - 1)|)
  let B : Finset (Fin n) := B_e ∪ B_T
  let Good : Finset (SimpleGraph.cycleGraph 4 →g G n) :=
    Finset.univ.filter (fun ψ : SimpleGraph.cycleGraph 4 →g G n ↦ ψ 0 ∉ B ∧ ψ 2 ∉ B)
  let Bad : Finset (SimpleGraph.cycleGraph 4 →g G n) := Finset.univ \ Good
  have hbad_sub : Bad ⊆
      (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G n ↦ ψ 0 ∈ B) ∪
      (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G n ↦ ψ 2 ∈ B) := by
    intro ψ hψ
    simp only [Bad, Good, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      not_and, not_not] at hψ
    by_cases h0 : ψ 0 ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ h0⟩)
  have hbad_card : (Bad.card : ℝ) ≤ 2 * η_B * (n : ℝ) ^ 4 := by
    have h0 := card_filter_cycleFour_mem_le_card_mul_cube (G n) B (by decide) cycleFour_cov_0123
    have h2 := card_filter_cycleFour_mem_le_card_mul_cube (G n) B (by decide) cycleFour_cov_2103
    have hle := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    have hle' : (Bad.card : ℝ) ≤ 2 * (B.card : ℝ) * (n : ℝ) ^ 3 := by
      have hcast : (Bad.card : ℝ) ≤
          (B.card * Fintype.card (Fin n) ^ 3 + B.card * Fintype.card (Fin n) ^ 3 : ℕ) :=
        by exact_mod_cast hle.trans (Nat.add_le_add h0 h2)
      push_cast at hcast
      simp only [Fintype.card_fin] at hcast
      linarith
    have hB_le : (B.card : ℝ) ≤ η_B * (n : ℝ) := by
      have hB_eq :
          ({x : Fin n | δ₁ * (p * (n : ℝ)) ≤
              |(Nat.card ((G n).neighborSet x) : ℝ) - p * (n : ℝ)|} ∪
            {x : Fin n | δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤
              |b x - p ^ M * (n : ℝ) ^ (N - 1)|}) = ↑(B_e ∪ B_T) := by
        ext x
        have hdeg : Nat.card ((G n).neighborSet x) = (G n).degree x :=
          Nat.card_eq_fintype_card.trans (SimpleGraph.card_neighborSet_eq_degree (G n) x)
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdeg]
        simp [B_e, B_T, b]
      rw [hB_eq, Set.ncard_coe_finset] at hB_card
      exact hB_card
    calc (Bad.card : ℝ) ≤ 2 * (B.card : ℝ) * (n : ℝ) ^ 3 := hle'
      _ ≤ 2 * (η_B * (n : ℝ)) * (n : ℝ) ^ 3 := by gcongr
      _ = 2 * η_B * (n : ℝ) ^ 4 := by ring
  have hgood_bound : (Good.card : ℝ) / (n : ℝ) ^ 4 ≤ p ^ 4 / c_12 + η / c_den := by
    have hterm_ge : ∀ ψ ∈ Good,
        ((1 - δ₁) * p * (n : ℝ)) ^ (4 * N) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 4 ≤
          (b (ψ 0) ^ 2 * ((G n).degree (ψ 0) : ℝ) ^ (2 * N)) *
            (b (ψ 2) ^ 2 * ((G n).degree (ψ 2) : ℝ) ^ (2 * N)) := by
      intro ψ hψ
      have hψ' := (Finset.mem_filter.mp hψ).2
      have h0_Be : ¬ δ₁ * (p * (n : ℝ)) ≤ |((G n).degree (ψ 0) : ℝ) - p * (n : ℝ)| := fun h ↦
        hψ'.1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h2_Be : ¬ δ₁ * (p * (n : ℝ)) ≤ |((G n).degree (ψ 2) : ℝ) - p * (n : ℝ)| := fun h ↦
        hψ'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h0_BT : ¬ δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤ |b (ψ 0) - p ^ M * (n : ℝ) ^ (N - 1)| :=
        fun h ↦ hψ'.1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h2_BT : ¬ δ₂ * (p ^ M * (n : ℝ) ^ (N - 1)) ≤ |b (ψ 2) - p ^ M * (n : ℝ) ^ (N - 1)| :=
        fun h ↦ hψ'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hd0 : (1 - δ₁) * p * (n : ℝ) ≤ ((G n).degree (ψ 0) : ℝ) := by
        have := (abs_lt.mp (lt_of_not_ge h0_Be)).1; linarith
      have hd2 : (1 - δ₁) * p * (n : ℝ) ≤ ((G n).degree (ψ 2) : ℝ) := by
        have := (abs_lt.mp (lt_of_not_ge h2_Be)).1; linarith
      have hb0 : (1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1) ≤ b (ψ 0) := by
        have := (abs_lt.mp (lt_of_not_ge h0_BT)).1; linarith
      have hb2 : (1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1) ≤ b (ψ 2) := by
        have := (abs_lt.mp (lt_of_not_ge h2_BT)).1; linarith
      have hd_base : 0 ≤ (1 - δ₁) * p * (n : ℝ) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁_lt_1.le) hp.1.le) hn_real.le
      have hb_base : 0 ≤ (1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₂_lt_1.le) (pow_nonneg hp.1.le M)) (by positivity)
      have hdp0 := pow_le_pow_left₀ hd_base hd0 (2 * N)
      have hdp2 := pow_le_pow_left₀ hd_base hd2 (2 * N)
      have hbp0 := pow_le_pow_left₀ hb_base hb0 2
      have hbp2 := pow_le_pow_left₀ hb_base hb2 2
      calc ((1 - δ₁) * p * (n : ℝ)) ^ (4 * N) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 4
          = (((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 2 *
                ((1 - δ₁) * p * (n : ℝ)) ^ (2 * N)) *
              (((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 2 *
                ((1 - δ₁) * p * (n : ℝ)) ^ (2 * N)) := by
            rw [show (4 * N : ℕ) = 2 * N + 2 * N by omega, pow_add]; ring
        _ ≤ (b (ψ 0) ^ 2 * ((G n).degree (ψ 0) : ℝ) ^ (2 * N)) *
              (b (ψ 2) ^ 2 * ((G n).degree (ψ 2) : ℝ) ^ (2 * N)) :=
            mul_le_mul (mul_le_mul hbp0 hdp0 (by positivity) (by positivity))
              (mul_le_mul hbp2 hdp2 (by positivity) (by positivity))
              (by positivity) (by positivity)
    have hsum_good :
        (Good.card : ℝ) *
            (((1 - δ₁) * p * (n : ℝ)) ^ (4 * N) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 4) ≤
          (Nat.card (graphTripleThreeThird T v₀ →g G n) : ℝ) := by
      have h1 :
          (Good.card : ℝ) *
              (((1 - δ₁) * p * (n : ℝ)) ^ (4 * N) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 4) ≤
            ∑ ψ ∈ Good, (b (ψ 0) ^ 2 * ((G n).degree (ψ 0) : ℝ) ^ (2 * N)) *
              (b (ψ 2) ^ 2 * ((G n).degree (ψ 2) : ℝ) ^ (2 * N)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hterm_ge
      have h2 :
          ∑ ψ ∈ Good, (b (ψ 0) ^ 2 * ((G n).degree (ψ 0) : ℝ) ^ (2 * N)) *
              (b (ψ 2) ^ 2 * ((G n).degree (ψ 2) : ℝ) ^ (2 * N)) ≤
            ∑ ψ : SimpleGraph.cycleGraph 4 →g G n,
              (b (ψ 0) ^ 2 * ((G n).degree (ψ 0) : ℝ) ^ (2 * N)) *
                (b (ψ 2) ^ 2 * ((G n).degree (ψ 2) : ℝ) ^ (2 * N)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
          fun _ _ _ ↦ by positivity
      have h3 :
          ∑ ψ : SimpleGraph.cycleGraph 4 →g G n,
              (b (ψ 0) ^ 2 * ((G n).degree (ψ 0) : ℝ) ^ (2 * N)) *
                (b (ψ 2) ^ 2 * ((G n).degree (ψ 2) : ℝ) ^ (2 * N)) =
            (Nat.card (graphTripleThreeThird T v₀ →g G n) : ℝ) := by
        rw [card_graphTripleThreeThird_hom_eq_sum_cycleFour]
        push_cast; rfl
      exact h1.trans (h2.trans_eq h3)
    have hpow_eq :
        ((1 - δ₁) * p * (n : ℝ)) ^ (4 * N) * ((1 - δ₂) * p ^ M * (n : ℝ) ^ (N - 1)) ^ 4 =
          c_den * (n : ℝ) ^ (8 * N - 4) := by
      dsimp only [c_den]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show M * 4 = 4 * M by omega, show (N - 1) * 4 = 4 * N - 4 by omega,
        show 4 * M + 4 * N = 4 * N + 4 * M by omega]
      calc (1 - δ₁) ^ (4 * N) * p ^ (4 * N) * (n : ℝ) ^ (4 * N) *
            ((1 - δ₂) ^ 4 * p ^ (4 * M) * (n : ℝ) ^ (4 * N - 4))
          = (1 - δ₁) ^ (4 * N) * (1 - δ₂) ^ 4 * (p ^ (4 * N) * p ^ (4 * M)) *
              ((n : ℝ) ^ (4 * N) * (n : ℝ) ^ (4 * N - 4)) := by ring
        _ = (1 - δ₁) ^ (4 * N) * (1 - δ₂) ^ 4 * p ^ (4 * N + 4 * M) * (n : ℝ) ^ (8 * N - 4) := by
            rw [← pow_add p, ← pow_add (n : ℝ), show 4 * N + (4 * N - 4) = 8 * N - 4 by omega]
    have hcard3_eq : (Nat.card (graphTripleThreeThird T v₀ →g G n) : ℝ) =
        TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n) *
          (n : ℝ) ^ (8 * N) := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hv_3, Fintype.card_fin,
        div_mul_cancel₀ _ (by positivity)]
    have hexp_n : (n : ℝ) ^ (8 * N) = (n : ℝ) ^ 4 * (n : ℝ) ^ (8 * N - 4) := by
      rw [← pow_add, show 4 + (8 * N - 4) = 8 * N by omega]
    rw [hpow_eq, hcard3_eq, hexp_n] at hsum_good
    have hdiv_n : (Good.card : ℝ) * c_den ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n) * (n : ℝ) ^ 4 :=
      le_of_mul_le_mul_right (by convert hsum_good using 1 <;> ring) (pow_pos hn_real (8 * N - 4))
    have hdiv_final : (Good.card : ℝ) / (n : ℝ) ^ 4 ≤
        TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n) / c_den := by
      rw [div_le_div_iff₀ (pow_pos hn_real 4) hc_den_pos]; exact hdiv_n
    calc (Good.card : ℝ) / (n : ℝ) ^ 4
        ≤ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n) / c_den :=
          hdiv_final
      _ ≤ (p ^ (4 * M + 4 + 4 * N) + η) / c_den := div_le_div_of_nonneg_right h3_n hc_den_pos.le
      _ = p ^ (4 * M + 4 + 4 * N) / c_den + η / c_den := add_div _ _ _
      _ = p ^ 4 / c_12 + η / c_den := by
          congr 1; dsimp only [c_den, c_12]
          rw [show 4 * M + 4 + 4 * N = 4 + (4 * M + 4 * N) by omega, pow_add,
            mul_comm (p ^ 4) (p ^ (4 * M + 4 * N)),
            mul_comm ((1 - δ₁) ^ (4 * N) * (1 - δ₂) ^ 4) (p ^ (4 * M + 4 * N)),
            mul_div_mul_left _ _ (pow_pos hp.1 _).ne']
  have htotal : (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) =
      (Good.card : ℝ) + (Bad.card : ℝ) :=
    card_cycleFour_hom_eq_add_sdiff (G n) Good
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin, htotal,
    add_div]
  have hbad_div : (Bad.card : ℝ) / (n : ℝ) ^ 4 ≤ 2 * η_B := by
    rw [div_le_iff₀ (pow_pos hn_real 4)]; exact hbad_card
  have hη_eq : η / c_den = p ^ 4 + ε - (p ^ 4 / c_12 + 2 * η_B) := by
    dsimp only [η]; exact mul_div_cancel_right₀ _ hc_den_pos.ne'
  linarith

/-- Isomorphism-invariant form of **Lemma 4.5** (`lemma:triple_third`): any three skeletal
graphs isomorphic respectively to $T$, $T'$, and $\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$
form a forcing set. -/
theorem isForcingSet_tripleThird_of_iso {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V)
    {H₁ H₂ H₃ : SkeletalGraph}
    (e₁ : H₁.2 ≃g T) (e₂ : H₂.2 ≃g graphTPrime T v₀)
    (e₃ : H₃.2 ≃g graphTripleThreeThird T v₀) :
    IsForcingSet {H₁, H₂, H₃} := by
  classical
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith]
  intro G p hp ht
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have he1_card : H₁.2.edgeSet.ncard = M := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₁]
  have he2_card : H₂.2.edgeSet.ncard = M + 1 := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₂]; exact (params_graphTPrime T v₀).2.1
  have he3_card : H₃.2.edgeSet.ncard = 4 * M + 4 + 4 * N := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₃]
    simpa only [vertexCount_eq_card] using (params_graphTripleThreeThird T v₀).2.1
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin T (G n))
      Filter.atTop (nhds (p ^ M)) := by
    have h := ht H₁ (Set.mem_insert _ _)
    rw [he1_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₁ (G n)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (M + 1))) := by
    have h := ht H₂ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [he2_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₂ (G n)
  have ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTripleThreeThird T v₀) (G n))
      Filter.atTop (nhds (p ^ (4 * M + 4 + 4 * N))) := by
    have h := ht H₃ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [he3_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₃ (G n)
  have hedge_low := tripleThird_edge_lower T v₀ hp ht1 ht2 ht3
  have hcyc_high := tripleThird_cycleFour_upper T v₀ hp ht1 ht2 ht3
  have hedge_tendsto := tendsto_homDensityFin_top_two_of_le_and_cycleGraph_two_mul
    (a := 2) le_rfl hp hedge_low hcyc_high
  have hc4_tendsto := tendsto_cycleFour_of_tendsto_top_two_and_le hedge_tendsto hcyc_high
  refine (isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith _).mp
    isForcingSet_edge_cycleFour G p hp ?_
  intro H hH
  rcases hH with rfl | rfl
  · have hm : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      rw [← edgeCount_def]; exact params_top_fin_two.2.1
    rwa [hm, pow_one]
  · have hm : (SimpleGraph.cycleGraph 4).edgeSet.ncard = 4 := by
      rw [← edgeCount_def]; exact (params_cycleGraph_even (a := 2) le_rfl).2.1
    rwa [hm]

/-- **Lemma 4.5** (`lemma:triple_third`): for any finite graph `T` with root `v₀`, the triple
$\mathcal{H}_3(T) = \{T, T', \mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')\}$ is forcing. -/
theorem isForcingSet_tripleThird {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v₀ : V) :
    IsForcingSet {toSkeletalGraph T,
      toSkeletalGraph (graphTPrime T v₀),
      toSkeletalGraph (graphTripleThreeThird T v₀)} :=
  isForcingSet_tripleThird_of_iso T v₀ (toSkeletalGraphIso _) (toSkeletalGraphIso _)
    (toSkeletalGraphIso _)

/-- Isomorphism-quotient form of **Lemma 4.5**: $\mathcal{H}_3(T)$ is forcing in
`FinGraphIso` for any `[Fintype V]`. -/
theorem isForcingIsoSet_tripleThird {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    IsForcingIsoSet {SimpleGraph.toFinGraphIso T,
      SimpleGraph.toFinGraphIso (graphTPrime T v₀),
      SimpleGraph.toFinGraphIso (graphTripleThreeThird T v₀)} := by
  have hfor := isForcingSet_tripleThird T v₀
  rw [← isForcingIsoSet_image_mk_iff] at hfor
  simpa only [Set.image_insert_eq, Set.image_singleton, mk_toSkeletalGraph_eq_toFinGraphIso]
    using hfor

end TripleThird

end Papers.arxiv_2312_05969
