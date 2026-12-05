module

/- Source paper attribution (adapted work):
Authors: António Girão, Kevin Hendrey, Freddie Illingworth, Florian Lehner, Lukas Michel,
Michael Savery, Raphael Steiner.
Title: Chromatic number is not tournament-local.
Source: arXiv:2305.15585v2 (arXiv20231204.tex), https://arxiv.org/abs/2305.15585v2,
DOI https://doi.org/10.1016/j.jctb.2024.04.005.
Copyright © 2023–2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode;
see Section 5 for disclaimer of warranties).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.Digraph.TournamentDomination
public import PaperLib.Combinatorics.FractionalColoring.Duality

/-!
# Tournament-Local Fractional Chromatic Number

This module formalizes Section 4 of Girão, Hendrey, Illingworth, Lehner, Michel, Savery, and
Steiner's *Chromatic number is not tournament-local* (`arXiv:2305.15585v2`, `arXiv20231204.tex`),
proving the Scott–Seymour fractional chromatic number observation: if every tournament
out-neighborhood of a finite simple graph `G` has fractional chromatic number at most `c ≥ 1`,
then `G` itself has fractional chromatic number at most `2 * (c + 1)`.

We also formalize the probabilistic characterization of `G.fractionalChromaticNumber ≤ r` used in
Section 4 — equivalence with a probability distribution on `G.indepSets` covering every vertex
with probability at least `1 / r` — together with concrete witnesses on `Fin 3` (`K_3` with
`Digraph.cycTournamentFinThree` and `Digraph.ofLinearOrder`).

## Main declarations

- `Papers.arxiv_2305_15585.fractionalChromaticNumber_le_iff_exists_indepSet_prob`: for `0 < r` on
  a finite graph `G`, `G.fractionalChromaticNumber ≤ r` iff there exists a probability distribution
  `p` on `G.indepSets` such that `1 / r ≤ G.vertexWeight p v` for every vertex `v`.
- `Papers.arxiv_2305_15585.fractionalChromaticNumber_le_two_mul_add_one_of_outNeighborSet`:
  Scott–Seymour's theorem: for `1 ≤ c`, a finite simple graph `G`, and a
  tournament `T` on the same vertex set, if
  `(G.induce (T.outNeighborSet v)).fractionalChromaticNumber ≤ c` for all `v`, then
  `G.fractionalChromaticNumber ≤ 2 * (c + 1)`.
- `Papers.arxiv_2305_15585.exists_fin_three_fractionalChromatic_tournament_witness`: concrete
  witness on `K_3` with `Digraph.cycTournamentFinThree` (`χ_f(K_3) = 3 ≤ 4 = 2 * (1 + 1)` with every
  out-neighborhood having `χ_f = 1`) and with `Digraph.ofLinearOrder` (vertex `0` has
  out-neighborhood `K_2` with `χ_f = 2`).

## Source correspondence

Corresponds to `arXiv20231204.tex`, Section 4
(`\label{sec:frac_chrom}`, lines 243–255):

- Probabilistic characterization of `χ_f(G) ≤ r` (Section 4 opening paragraph):
  `Papers.arxiv_2305_15585.fractionalChromaticNumber_le_iff_exists_indepSet_prob`.
- Theorem `\label{thm:frac}`:
  `Papers.arxiv_2305_15585.fractionalChromaticNumber_le_two_mul_add_one_of_outNeighborSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15585

open Finset SimpleGraph

section FractionalProbChar

variable {V : Type*} [Fintype V]

/-- Probabilistic characterization of `G.fractionalChromaticNumber ≤ r` for `0 < r`:
`G.fractionalChromaticNumber ≤ r` holds if and only if there is a probability distribution
`p : Finset V → ℝ` supported on `G.indepSets` (`0 ≤ p S`, `∑ S ∈ G.indepSets, p S = 1`) such that
every vertex `v` is covered with probability at least `1 / r`. -/
theorem fractionalChromaticNumber_le_iff_exists_indepSet_prob {G : SimpleGraph V} {r : ℝ}
    (hr : 0 < r) :
    G.fractionalChromaticNumber ≤ r ↔
      ∃ p : Finset V → ℝ,
        (∀ S ∈ G.indepSets, 0 ≤ p S) ∧
        G.totalWeight p = 1 ∧
        ∀ v : V, 1 / r ≤ G.vertexWeight p v := by
  classical
  constructor
  · intro hle
    obtain ⟨γ, hγ, hγ_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
    have hγ_le : G.totalWeight γ ≤ r := hγ_tot.le.trans hle
    let slack : ℝ := 1 - G.totalWeight γ / r
    have hslack_nonneg : 0 ≤ slack := by
      dsimp only [slack]
      have : G.totalWeight γ / r ≤ 1 := (div_le_one hr).mpr hγ_le
      linarith
    let p : Finset V → ℝ := fun S ↦ γ S / r + if S = ∅ then slack else 0
    refine ⟨p, ?_, ?_, ?_⟩
    · intro S hS
      dsimp only [p]
      have h1 : 0 ≤ γ S / r := div_nonneg (hγ.nonneg hS) hr.le
      split_ifs
      · linarith
      · linarith
    · rw [totalWeight_def]
      have hsum :
          ∑ S ∈ G.indepSets, p S =
            (∑ S ∈ G.indepSets, γ S) / r +
              ∑ S ∈ G.indepSets, (if S = ∅ then slack else 0) := by
        simp only [p, Finset.sum_add_distrib, Finset.sum_div]
      rw [hsum, ← totalWeight_def, Finset.sum_ite_eq' G.indepSets ∅,
        ite_eq_left (G.empty_mem_indepSets)]
      dsimp only [slack]
      ring
    · intro v
      rw [vertexWeight_def]
      have hsub :
          ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset, p S =
            (∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
              γ S) / r := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Set.Finite.mem_toFinset] at hS
        have hne : S ≠ ∅ := Finset.ne_empty_of_mem hS.2
        simp [p, hne]
      rw [hsub, ← vertexWeight_def]
      exact div_le_div_of_nonneg_right (hγ.one_le_vertexWeight v) hr.le
  · rintro ⟨p, hp_nonneg, hp_tot, hp_cov⟩
    let γ : Finset V → ℝ := fun S ↦ r * p S
    have hγ : G.IsFractionalColoring γ := by
      refine ⟨fun S hS ↦ mul_nonneg hr.le (hp_nonneg S hS), fun v ↦ ?_⟩
      rw [vertexWeight_def]
      have hmul :
          ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset,
            r * p S = r * G.vertexWeight p v := by
        rw [vertexWeight_def, Finset.mul_sum]
      change 1 ≤ _
      rw [hmul]
      have h1 : r * (1 / r) ≤ r * G.vertexWeight p v :=
        mul_le_mul_of_nonneg_left (hp_cov v) hr.le
      rwa [mul_one_div_cancel hr.ne'] at h1
    have htot : G.totalWeight γ = r := by
      rw [totalWeight_def]
      change ∑ S ∈ G.indepSets, r * p S = r
      rw [← Finset.mul_sum, ← totalWeight_def, hp_tot, mul_one]
    exact (G.fractionalChromaticNumber_le_totalWeight hγ).trans_eq htot

end FractionalProbChar

section FractionalTournamentLocal

/-- Lifting an independent set of `G.induce s` along `Subtype.val` yields an independent set of
`G`. -/
private lemma isIndepSet_image_val_of_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    [DecidableEq V] {I : Finset s} (hI : (G.induce s).IsIndepSet (I : Set s)) :
    G.IsIndepSet ((I.image Subtype.val : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact hI hx hy (fun hxy ↦ hab (congrArg Subtype.val hxy)) hadj

variable {V : Type*} [Fintype V]

/-- Pushing a nonnegative independent-set weight function `p` on `G.induce s` forward to `G`
via `Subtype.val` preserves total weight and vertex coverage on `s`. -/
private lemma pushforward_induce_weights {G : SimpleGraph V} {s : Set V} [Fintype s]
    [DecidableEq V] {p : Finset s → ℝ}
    (hp_nonneg : ∀ I ∈ (G.induce s).indepSets, 0 ≤ p I) :
    let q : Finset V → ℝ := fun S ↦
      ∑ I ∈ (G.induce s).indepSets.filter (fun I ↦ I.image Subtype.val = S), p I
    (∀ S ∈ G.indepSets, 0 ≤ q S) ∧
    G.totalWeight q = (G.induce s).totalWeight p ∧
    ∀ u : s, G.vertexWeight q u.1 = (G.induce s).vertexWeight p u := by
  classical
  intro q
  have hq_nonneg : ∀ S ∈ G.indepSets, 0 ≤ q S := fun S _ ↦
    Finset.sum_nonneg fun I hI ↦ hp_nonneg I (Finset.mem_filter.mp hI).1
  have hmaps : ∀ I ∈ (G.induce s).indepSets, I.image Subtype.val ∈ G.indepSets := fun I hI ↦
    mem_indepSets_iff.mpr (isIndepSet_image_val_of_induce (mem_indepSets_iff.mp hI))
  have htot : G.totalWeight q = (G.induce s).totalWeight p := by
    rw [totalWeight_def, totalWeight_def]
    exact (Finset.sum_fiberwise_of_maps_to hmaps p)
  have hcov : ∀ u : s, G.vertexWeight q u.1 = (G.induce s).vertexWeight p u := by
    intro u
    rw [vertexWeight_def, vertexWeight_def]
    let A : Finset (Finset s) :=
      (Set.toFinite {I : Finset s | (G.induce s).IsIndepSet (I : Set s) ∧ u ∈ I}).toFinset
    let B : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ u.1 ∈ S}).toFinset
    have hmaps_u : ∀ I ∈ A, I.image Subtype.val ∈ B := by
      intro I hI
      rw [Set.Finite.mem_toFinset] at hI ⊢
      exact ⟨isIndepSet_image_val_of_induce hI.1, Finset.mem_image_of_mem Subtype.val hI.2⟩
    have hfilt : ∀ S ∈ B,
        (G.induce s).indepSets.filter (fun I ↦ I.image Subtype.val = S) =
          A.filter (fun I ↦ I.image Subtype.val = S) := by
      intro S hS
      rw [Set.Finite.mem_toFinset] at hS
      ext I
      simp only [Finset.mem_filter, mem_indepSets_iff, A, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hI, rfl⟩
        have hu_im : u.1 ∈ I.image Subtype.val := hS.2
        obtain ⟨u', hu'I, hu'eq⟩ := Finset.mem_image.mp hu_im
        exact ⟨⟨hI, (Subtype.ext hu'eq) ▸ hu'I⟩, rfl⟩
      · rintro ⟨⟨hI, _⟩, rfl⟩
        exact ⟨hI, rfl⟩
    calc
      ∑ S ∈ B, q S
        = ∑ S ∈ B, ∑ I ∈ A.filter (fun I ↦ I.image Subtype.val = S), p I :=
          Finset.sum_congr rfl fun S hS ↦ by simp only [q, hfilt S hS]
      _ = ∑ I ∈ A, p I := Finset.sum_fiberwise_of_maps_to hmaps_u p
  exact ⟨hq_nonneg, htot, hcov⟩

/-- **Scott–Seymour fractional tournament-locality theorem**: for `1 ≤ c`, a finite simple graph
`G`, and a tournament `T` on the same vertex set `V`, if every out-neighborhood `T.outNeighborSet v`
induces a subgraph of `G` with fractional chromatic number at most `c`, then
`G.fractionalChromaticNumber ≤ 2 * (c + 1)`. -/
theorem fractionalChromaticNumber_le_two_mul_add_one_of_outNeighborSet {G : SimpleGraph V}
    {T : Digraph V} {c : ℝ} (hc : 1 ≤ c) (hT : T.IsTournament)
    (hlocal : ∀ v : V,
      ∀ [Fintype (T.outNeighborSet v)],
        (G.induce (T.outNeighborSet v)).fractionalChromaticNumber ≤ c) :
    G.fractionalChromaticNumber ≤ 2 * (c + 1) := by
  classical
  cases isEmpty_or_nonempty V
  · have hzero : G.fractionalChromaticNumber = 0 := by
      refine le_antisymm ?_ G.fractionalChromaticNumber_nonneg
      have h0 : G.IsFractionalColoring (fun _ ↦ 0) :=
        ⟨fun _ _ ↦ le_rfl, fun v ↦ isEmptyElim v⟩
      have htot : G.totalWeight (fun _ ↦ 0) = 0 := by
        rw [totalWeight_def, Finset.sum_const_zero]
      exact (G.fractionalChromaticNumber_le_totalWeight h0).trans_eq htot
    rw [hzero]
    linarith
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c + 1 := by linarith
  have h2c1_pos : 0 < 2 * (c + 1) := by linarith
  obtain ⟨w, hw_nonneg, hw_sum, hw_in⟩ := hT.exists_prob_closedInNeighborhood_ge_half
  have hpush : ∀ v : V, ∃ q : Finset V → ℝ,
      (∀ S ∈ G.indepSets, 0 ≤ q S) ∧
      G.totalWeight q = 1 ∧
      ∀ u : V, T.Adj v u → 1 / c ≤ G.vertexWeight q u := by
    intro v
    obtain ⟨p, hp_nonneg, hp_tot, hp_cov⟩ :=
      (fractionalChromaticNumber_le_iff_exists_indepSet_prob hc_pos).mp (hlocal v)
    obtain ⟨hq_nonneg, hq_tot, hq_cov⟩ := pushforward_induce_weights hp_nonneg
    refine ⟨_, hq_nonneg, hq_tot.trans hp_tot, fun u hvu ↦ ?_⟩
    have hu_mem : u ∈ T.outNeighborSet v := hvu
    rw [hq_cov ⟨u, hu_mem⟩]
    exact hp_cov ⟨u, hu_mem⟩
  choose q hq_nonneg hq_tot hq_cov using hpush
  let pMix : Finset V → ℝ := fun S ↦
    ∑ v : V, w v * ((1 / (c + 1)) * (if S = {v} then 1 else 0) + (c / (c + 1)) * q v S)
  rw [fractionalChromaticNumber_le_iff_exists_indepSet_prob h2c1_pos]
  refine ⟨pMix, ?_, ?_, ?_⟩
  · intro S hS
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (hw_nonneg v) (add_nonneg ?_ ?_)
    · apply mul_nonneg (by positivity)
      split_ifs <;> norm_num
    · exact mul_nonneg (by positivity) (hq_nonneg v S hS)
  · rw [totalWeight_def]
    simp only [pMix]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        ∑ S ∈ G.indepSets,
          w v * ((1 / (c + 1)) * (if S = {v} then 1 else 0) + (c / (c + 1)) * q v S) = w v := by
      intro v
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_ite_eq' G.indepSets {v}, ite_eq_left (G.singleton_mem_indepSets v),
        ← totalWeight_def, hq_tot v]
      have h1 : (1 / (c + 1)) * 1 + (c / (c + 1)) * 1 = 1 := by
        field_simp [hc1_pos.ne']
        ring
      rw [h1, mul_one]
    simp_rw [hinner]
    exact hw_sum
  · intro u
    rw [vertexWeight_def]
    simp only [pMix]
    rw [Finset.sum_comm]
    let Au : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ u ∈ S}).toFinset
    have hterm_nonneg : ∀ v : V,
        0 ≤ ∑ S ∈ Au,
          w v * ((1 / (c + 1)) * (if S = {v} then 1 else 0) + (c / (c + 1)) * q v S) := by
      intro v
      refine Finset.sum_nonneg fun S hS ↦ mul_nonneg (hw_nonneg v) (add_nonneg ?_ ?_)
      · apply mul_nonneg (by positivity)
        split_ifs <;> norm_num
      · rw [Set.Finite.mem_toFinset] at hS
        exact mul_nonneg (by positivity) (hq_nonneg v S (mem_indepSets_iff.mpr hS.1))
    have hterm_ge : ∀ v : V, v ∈ T.closedInNeighborhood u →
        w v * (1 / (c + 1)) ≤
          ∑ S ∈ Au,
            w v * ((1 / (c + 1)) * (if S = {v} then 1 else 0) + (c / (c + 1)) * q v S) := by
      intro v hv
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg v)
      have hsing_nonneg : 0 ≤ (1 / (c + 1)) * ∑ S ∈ Au, (if S = {v} then (1 : ℝ) else 0) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ ↦ by split_ifs <;> norm_num)
      have hq_sum_nonneg : 0 ≤ (c / (c + 1)) * ∑ S ∈ Au, q v S := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S hS ↦ ?_)
        rw [Set.Finite.mem_toFinset] at hS
        exact hq_nonneg v S (mem_indepSets_iff.mpr hS.1)
      rcases Digraph.mem_closedInNeighborhood_iff.mp hv with rfl | hvu
      · have hu_mem : ({v} : Finset V) ∈ Au := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨mem_indepSets_iff.mp (G.singleton_mem_indepSets v), Finset.mem_singleton_self v⟩
        rw [Finset.sum_ite_eq' Au {v}, ite_eq_left hu_mem, mul_one]
        linarith
      · have hcov_u : 1 / c ≤ ∑ S ∈ Au, q v S := by
          simpa [Au, vertexWeight_def] using hq_cov v u hvu
        have hscaled : 1 / (c + 1) ≤ (c / (c + 1)) * ∑ S ∈ Au, q v S := by
          calc
            1 / (c + 1) = (c / (c + 1)) * (1 / c) := by field_simp [hc_pos.ne', hc1_pos.ne']
            _ ≤ (c / (c + 1)) * ∑ S ∈ Au, q v S := mul_le_mul_of_nonneg_left hcov_u (by positivity)
        linarith
    have hsum_ge :
        ∑ v : V, (T.closedInNeighborhood u).indicator w v * (1 / (c + 1)) ≤
          ∑ v : V, ∑ S ∈ Au,
            w v * ((1 / (c + 1)) * (if S = {v} then 1 else 0) + (c / (c + 1)) * q v S) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hv : v ∈ T.closedInNeighborhood u
      · rw [Set.indicator_of_mem hv]
        exact hterm_ge v hv
      · rw [Set.indicator_of_notMem hv, zero_mul]
        exact hterm_nonneg v
    calc
      1 / (2 * (c + 1))
        = (1 / 2) * (1 / (c + 1)) := by field_simp [hc1_pos.ne']
      _ ≤ (∑ v : V, (T.closedInNeighborhood u).indicator w v) * (1 / (c + 1)) :=
          mul_le_mul_of_nonneg_right (hw_in u) (by positivity)
      _ = ∑ v : V, (T.closedInNeighborhood u).indicator w v * (1 / (c + 1)) :=
          Finset.sum_mul ..
      _ ≤ ∑ v : V, ∑ S ∈ Au,
            w v * ((1 / (c + 1)) * (if S = {v} then 1 else 0) + (c / (c + 1)) * q v S) :=
          hsum_ge

end FractionalTournamentLocal

section Witnesses

/-- Concrete intended-domain witness for
`Papers.arxiv_2305_15585.fractionalChromaticNumber_le_two_mul_add_one_of_outNeighborSet` on `K_3`:
with the cyclic tournament `Digraph.cycTournamentFinThree`, every out-neighborhood is a singleton
with fractional chromatic number `1`, and `(⊤ : SimpleGraph (Fin 3)).fractionalChromaticNumber = 3
≤ 4 = 2 * (1 + 1)`; with the transitive tournament `Digraph.ofLinearOrder`, vertex `0`'s
out-neighborhood induces `K_2` with fractional chromatic number `2`. -/
theorem exists_fin_three_fractionalChromatic_tournament_witness :
    (Digraph.cycTournamentFinThree.IsTournament ∧
      (⊤ : SimpleGraph (Fin 3)).fractionalChromaticNumber = 3 ∧
      (∀ v : Fin 3, ∀ [Fintype (Digraph.cycTournamentFinThree.outNeighborSet v)],
        ((⊤ : SimpleGraph (Fin 3)).induce
          (Digraph.cycTournamentFinThree.outNeighborSet v)).fractionalChromaticNumber = 1) ∧
      (⊤ : SimpleGraph (Fin 3)).fractionalChromaticNumber ≤ 2 * (1 + 1)) ∧
    ((Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsTournament ∧
      ∀ [Fintype ((Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outNeighborSet 0)],
        ((⊤ : SimpleGraph (Fin 3)).induce
          ((Digraph.ofLinearOrder
            (inferInstance : LinearOrder (Fin 3))).outNeighborSet 0)).fractionalChromaticNumber =
          2) := by
  have htop3 : (⊤ : SimpleGraph (Fin 3)).fractionalChromaticNumber = 3 := by
    simpa [Fintype.card_fin] using fractionalChromaticNumber_top (V := Fin 3)
  refine ⟨⟨Digraph.isTournament_cycTournamentFinThree, htop3, fun v {_} ↦ ?_, by linarith⟩,
    ⟨Digraph.isTournament_ofLinearOrder _, fun {_} ↦ ?_⟩⟩
  · have hsub : Subsingleton (Digraph.cycTournamentFinThree.outNeighborSet v) := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases v <;> fin_cases a <;> fin_cases b <;>
        simp [Digraph.mem_outNeighborSet_iff, Digraph.cycTournamentFinThree_adj] at ha hb ⊢
    have hne : Nonempty (Digraph.cycTournamentFinThree.outNeighborSet v) := by
      fin_cases v
      · exact ⟨⟨1, Digraph.mem_outNeighborSet_iff.mpr (by decide)⟩⟩
      · exact ⟨⟨2, Digraph.mem_outNeighborSet_iff.mpr (by decide)⟩⟩
      · exact ⟨⟨0, Digraph.mem_outNeighborSet_iff.mpr (by decide)⟩⟩
    have hbot :
        (⊤ : SimpleGraph (Fin 3)).induce (Digraph.cycTournamentFinThree.outNeighborSet v) = ⊥ :=
      eq_bot_iff_forall_not_adj.mpr fun a b hadj ↦ hadj.ne (Subsingleton.elim a b)
    rw [hbot]
    exact fractionalChromaticNumber_bot_of_nonempty
  · let T : Digraph (Fin 3) := Digraph.ofLinearOrder inferInstance
    let e : Fin 2 ≃ T.outNeighborSet 0 :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_pos i⟩
        invFun := fun x ↦ x.1.pred (Fin.pos_iff_ne_zero.mp x.2)
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 (Fin.pos_iff_ne_zero.mp x.2)) }
    let iso : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 3)).induce (T.outNeighborSet 0) :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by
          simp only [induce_adj, top_adj, ne_eq]
          exact (Subtype.val_injective.comp e.injective).eq_iff.not }
    rw [← iso.fractionalChromaticNumber_eq, fractionalChromaticNumber_top_fin_two]

end Witnesses

end Papers.arxiv_2305_15585
