/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10014.Defs

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Entropy Proof of the Shortest-Path Counting Bound

This module formalizes the entropy proof of Theorem 1 and the abstract bound from
`arXiv:2311.10014` (*On the Number of Shortest Paths in Graphs* by Itai Benjamini and
Elad Tzalik), together with a general layer-product upper bound and counterexamples at
distance `0`.

## Main declarations

* `Papers.arxiv_2311_10014.counting_shortest_paths_of_layer_prod_le`:
  general layer-product upper bound `n_G(x, y)^2 ≤ d₀ * dₜ * ∏ i, M i` via forward and
  reverse Shannon-entropy chain rules on the uniform distribution over shortest paths.
* `Papers.arxiv_2311_10014.counting_shortest_paths_unreachable`,
  `Papers.arxiv_2311_10014.shortestPathCount_self_le_one`,
  `Papers.arxiv_2311_10014.theorem1Bound_zero_ge_two`,
  `Papers.arxiv_2311_10014.counting_shortest_paths_sq_le`,
  `Papers.arxiv_2311_10014.counting_shortest_paths`,
  `Papers.arxiv_2311_10014.counting_shortest_paths_abstract`:
  Theorem 1 and the abstract bound for all bounded-degree multigraphs.
* `Papers.arxiv_2311_10014.exists_theorem1Bound_lt_self_delta_zero`,
  `Papers.arxiv_2311_10014.exists_theorem1Bound_lt_self_delta_one`:
  counterexamples showing Theorem 1 fails at `t = 0` (`x = y`) for `Δ ≤ 1`.
-/

public section

namespace Papers.arxiv_2311_10014

open scoped BigOperators ENNReal
open Graph InformationTheory MeasureTheory Set

universe u v

section EntropySupportBounds

private lemma sum_measureReal_eq_one {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∑ v : Y, μ.real {v} = 1 := by
  have hsum : (∑ v : Y, μ {v}) = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  calc
    ∑ v : Y, μ.real {v} = (∑ v : Y, μ {v}).toReal := by
      simp_rw [Measure.real]
      exact (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _).symm
    _ = 1 := by rw [hsum, ENNReal.toReal_one]

private theorem condEntropyRVReal_le_sum_mul_log {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (S : Y → Finset X)
    (hsupp : ∀ v : Y, P (V ⁻¹' {v}) ≠ 0 → ∀ ω : Ω, V ω = v → U ω ∈ S v) :
    condEntropyRVReal U V P ≤ ∑ v : Y, (P.map V).real {v} * Real.log ((S v).card : ℝ) := by
  classical
  rw [condEntropyRVReal_def, condEntropyReal_def]
  set ρ : Measure (X × Y) := P.map fun ω ↦ (U ω, V ω)
  have hρprob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).mpr inferInstance
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  rw [hsnd]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hv : P (V ⁻¹' {v}) = 0
  · have hmap0 : P.map V {v} = 0 := by
      rw [Measure.map_apply_of_aemeasurable hV (measurableSet_singleton v), hv]
    have hmap_real0 : (P.map V).real {v} = 0 := by simp [Measure.real, hmap0]
    have hρ0 : ∀ x : X, ρ.real {(x, v)} = 0 := fun x ↦ by
      have hm : ρ {(x, v)} ≤ P.map V {v} := by
        rw [← hsnd, Measure.snd_apply (measurableSet_singleton v)]
        exact measure_mono (Set.singleton_subset_iff.2 rfl)
      have h0 : ρ {(x, v)} = 0 := le_antisymm (hm.trans_eq hmap0) bot_le
      simp [Measure.real, h0]
    simp [hmap_real0, hρ0]
  · have hmap_ne : P.map V {v} ≠ 0 := by
      rwa [Measure.map_apply_of_aemeasurable hV (measurableSet_singleton v)]
    have hmap_pos : 0 < (P.map V).real {v} :=
      ENNReal.toReal_pos hmap_ne (measure_ne_top (P.map V) {v})
    have hne_pre : (V ⁻¹' {v}).Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun h ↦ hv (by rw [h, measure_empty])
    obtain ⟨ω₀, hω₀⟩ := hne_pre
    have hω₀' : V ω₀ = v := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hω₀)
    have hS_pos : 0 < (S v).card := Finset.card_pos.2 ⟨U ω₀, hsupp v hv ω₀ hω₀'⟩
    have hS_real_pos : (0 : ℝ) < (S v).card := Nat.cast_pos.2 hS_pos
    have hout : ∀ x : X, x ∉ S v → ρ.real {(x, v)} = 0 := fun x hx ↦ by
      have hempty : (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, v)} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hxω hvω
        exact hx (hxω ▸ hsupp v hv ω hvω)
      have hm0 : ρ {(x, v)} = 0 := by
        rw [Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton _), hempty,
          measure_empty]
      simp [Measure.real, hm0]
    have hsum_meas : ∑ x : X, ρ {(x, v)} = P.map V {v} := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset X))
          (fun x : X ↦ ({(x, v)} : Set (X × Y))) := by
        intro x _ y _ hxy
        exact Set.disjoint_singleton.2 fun h ↦ hxy (Prod.ext_iff.1 h).1
      have hunion : (⋃ x ∈ (Finset.univ : Finset X), ({(x, v)} : Set (X × Y))) =
          Prod.snd ⁻¹' {v} := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [← measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton (x, v), hunion,
        ← Measure.snd_apply (measurableSet_singleton v), hsnd]
    have hsum_p : ∑ x : X, ρ.real {(x, v)} = (P.map V).real {v} := by
      simp_rw [Measure.real]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _, hsum_meas]
    let p : X → ℝ := fun x ↦ ρ.real {(x, v)}
    let q : X → ℝ := fun x ↦ if x ∈ S v then (P.map V).real {v} / (S v).card else 0
    have hp₀ : ∀ x : X, 0 ≤ p x := fun _ ↦ measureReal_nonneg
    have hq₀ : ∀ x : X, 0 ≤ q x := fun x ↦ by
      dsimp only [q]
      split_ifs <;> positivity
    have hsum_q : ∑ x : X, q x = (P.map V).real {v} := by
      have hfilt : ∑ x : X, q x = ∑ x ∈ S v, (P.map V).real {v} / (S v).card := by
        dsimp only [q]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext x; simp) fun x _ ↦ rfl
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_real_pos.ne']
    have hsupp_q : ∀ x : X, q x = 0 → p x = 0 := fun x hqx ↦ by
      dsimp only [q] at hqx
      by_cases hxS : x ∈ S v
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxS h] at hqx
        exfalso
        exact (div_pos hmap_pos hS_real_pos).ne' hqx
      · exact hout x hxS
    have hkl := discreteKLDiv_nonneg_of_sum_le hp₀ hq₀ (hsum_q.trans hsum_p.symm).le hsupp_q
    rw [discreteKLDiv_eq_sum] at hkl
    have hterm : ∀ x : X, p x * Real.log (p x / q x) =
        p x * Real.log ((S v).card : ℝ) - p x * Real.log ((P.map V).real {v} / p x) := fun x ↦ by
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hxS : x ∈ S v := by
          by_contra hx
          exact hpx (hout x hx)
        have hqx : q x = (P.map V).real {v} / (S v).card := by
          dsimp only [q]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hxS h
        have hpx_pos : 0 < p x := lt_of_le_of_ne (hp₀ x) (Ne.symm hpx)
        rw [hqx, div_div_eq_mul_div, mul_comm (p x) ((S v).card : ℝ), mul_div_assoc,
          Real.log_mul hS_real_pos.ne' (div_pos hpx_pos hmap_pos).ne',
          show Real.log (p x / (P.map V).real {v}) = -Real.log ((P.map V).real {v} / p x) by
            rw [← inv_div, Real.log_inv]]
        ring
    have hsum_p' : ∑ x : X, p x = (P.map V).real {v} := hsum_p
    simp_rw [hterm] at hkl
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p'] at hkl
    linarith

private theorem condEntropyRVReal_le_log {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (S : Y → Finset X) {B : ℕ}
    (hsupp : ∀ v : Y, P (V ⁻¹' {v}) ≠ 0 → (∀ ω : Ω, V ω = v → U ω ∈ S v) ∧ (S v).card ≤ B) :
    condEntropyRVReal U V P ≤ Real.log (B : ℝ) := by
  have h1 := condEntropyRVReal_le_sum_mul_log hU hV S fun v hv ↦ (hsupp v hv).1
  have hprob : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV).mpr inferInstance
  have h2 : ∑ v : Y, (P.map V).real {v} * Real.log ((S v).card : ℝ) ≤
      ∑ v : Y, (P.map V).real {v} * Real.log (B : ℝ) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : P (V ⁻¹' {v}) = 0
    · have hmap0 : P.map V {v} = 0 := by
        rw [Measure.map_apply_of_aemeasurable hV (measurableSet_singleton v), hv]
      rw [Measure.real, hmap0, ENNReal.toReal_zero, zero_mul, zero_mul]
    · have hne_pre : (V ⁻¹' {v}).Nonempty := by
        by_contra h
        exact hv (by rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty])
      obtain ⟨ω₀, hω₀⟩ := hne_pre
      have hω₀' : V ω₀ = v := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hω₀)
      have hS_pos : 0 < (S v).card := Finset.card_pos.2 ⟨U ω₀, (hsupp v hv).1 ω₀ hω₀'⟩
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.2 hS_pos) (Nat.cast_le.2 (hsupp v hv).2))
        measureReal_nonneg
  rw [← Finset.sum_mul, sum_measureReal_eq_one (P.map V), one_mul] at h2
  exact h1.trans h2

private theorem shannonEntropyRVReal_le_log {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P)
    (S : Finset X) {B : ℕ} (hsupp : ∀ ω : Ω, U ω ∈ S) (hcard : S.card ≤ B) :
    shannonEntropyRVReal U P ≤ Real.log (B : ℝ) := by
  rw [← condEntropyRVReal_const_right () hU]
  exact condEntropyRVReal_le_log hU (aemeasurable_const (b := ())) (fun _ ↦ S)
    fun _ _ ↦ ⟨fun ω _ ↦ hsupp ω, hcard⟩

private theorem condEntropyRVReal_add_condEntropyRVReal_le_log {Ω X₁ X₂ Y : Type*}
    [MeasurableSpace Ω]
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U₁ : Ω → X₁} {U₂ : Ω → X₂} {V : Ω → Y}
    (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P) (hV : AEMeasurable V P)
    (S₁ : Y → Finset X₁) (S₂ : Y → Finset X₂) {M : ℕ}
    (hsupp : ∀ v : Y, P (V ⁻¹' {v}) ≠ 0 →
      (∀ ω : Ω, V ω = v → U₁ ω ∈ S₁ v ∧ U₂ ω ∈ S₂ v) ∧ (S₁ v).card * (S₂ v).card ≤ M) :
    condEntropyRVReal U₁ V P + condEntropyRVReal U₂ V P ≤ Real.log (M : ℝ) := by
  have h1 := condEntropyRVReal_le_sum_mul_log hU₁ hV S₁ fun v hv ω hω ↦
    ((hsupp v hv).1 ω hω).1
  have h2 := condEntropyRVReal_le_sum_mul_log hU₂ hV S₂ fun v hv ω hω ↦
    ((hsupp v hv).1 ω hω).2
  have hprob : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV).mpr inferInstance
  have hsum :
      ∑ v : Y, (P.map V).real {v} * Real.log ((S₁ v).card : ℝ) +
        ∑ v : Y, (P.map V).real {v} * Real.log ((S₂ v).card : ℝ) ≤
      ∑ v : Y, (P.map V).real {v} * Real.log (M : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : P (V ⁻¹' {v}) = 0
    · have hmap0 : P.map V {v} = 0 := by
        rw [Measure.map_apply_of_aemeasurable hV (measurableSet_singleton v), hv]
      rw [Measure.real, hmap0, ENNReal.toReal_zero, zero_mul, zero_mul, add_zero, zero_mul]
    · have hne_pre : (V ⁻¹' {v}).Nonempty := by
        by_contra h
        exact hv (by rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty])
      obtain ⟨ω₀, hω₀⟩ := hne_pre
      have hω₀' : V ω₀ = v := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hω₀)
      have h1_pos : (0 : ℝ) < (S₁ v).card :=
        Nat.cast_pos.2 (Finset.card_pos.2 ⟨U₁ ω₀, ((hsupp v hv).1 ω₀ hω₀').1⟩)
      have h2_pos : (0 : ℝ) < (S₂ v).card :=
        Nat.cast_pos.2 (Finset.card_pos.2 ⟨U₂ ω₀, ((hsupp v hv).1 ω₀ hω₀').2⟩)
      have hlog : Real.log ((S₁ v).card : ℝ) + Real.log ((S₂ v).card : ℝ) ≤ Real.log (M : ℝ) := by
        rw [← Real.log_mul h1_pos.ne' h2_pos.ne', ← Nat.cast_mul]
        exact Real.log_le_log (by rw [Nat.cast_mul]; exact mul_pos h1_pos h2_pos)
          (Nat.cast_le.2 (hsupp v hv).2)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hlog measureReal_nonneg
  rw [← Finset.sum_mul, sum_measureReal_eq_one (P.map V), one_mul] at hsum
  exact (add_le_add h1 h2).trans hsum

private theorem shannonEntropyRVReal_pi_fin_succ_le {Ω α γ : Type*} [MeasurableSpace Ω]
    {m : ℕ} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Fin (m + 1) → Ω → α) (X : Fin m → Ω → γ)
    (hE : ∀ k, AEMeasurable (E k) P)
    (hstep : ∀ i : Fin m, ∃ g : (∀ _j : Fin i.succ.1, α) → γ,
      Measurable g ∧ g ∘ (fun ω j ↦ E ⟨j.1, j.isLt.trans i.succ.isLt⟩ ω) = X i) :
    shannonEntropyRVReal (fun ω k ↦ E k ω) P ≤
      shannonEntropyRVReal (E 0) P + ∑ i : Fin m, condEntropyRVReal (E i.succ) (X i) P := by
  rw [shannonEntropyRVReal_pi_fin hE, Fin.sum_univ_succ]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
  · have hV0 : AEMeasurable
        (fun ω (j : Fin (0 : Fin (m + 1)).1) ↦
          E ⟨j.1, j.isLt.trans (0 : Fin (m + 1)).isLt⟩ ω) P :=
      AEMeasurable.of_eval fun j ↦ hE _
    have hle0 := condEntropyRVReal_le_comp_right (hE 0) hV0
      (measurable_const : Measurable (fun _ : (∀ _j : Fin (0 : Fin (m + 1)).1, α) ↦ ()))
    rw [Function.comp_def, condEntropyRVReal_const_right () (hE 0)] at hle0
    exact hle0
  · obtain ⟨g, hg, hcomp⟩ := hstep i
    have hVi : AEMeasurable
        (fun ω (j : Fin i.succ.1) ↦ E ⟨j.1, j.isLt.trans i.succ.isLt⟩ ω) P :=
      AEMeasurable.of_eval fun j ↦ hE _
    have hle := condEntropyRVReal_le_comp_right (hE i.succ) hVi hg
    rwa [hcomp] at hle

end EntropySupportBounds

section GeneralLayerBound

private noncomputable def towardFartherVertex {α : Type u} {β : Type v} (G : Graph α β)
    (z : α) (e : β) : α := by
  classical
  exact if h : ∃ v : α, ∃ u : α, G.IsLink e u v ∧ G.edist z u < G.edist z v then
    Classical.choose h
  else z

private lemma towardFartherVertex_eq {α : Type u} {β : Type v} (G : Graph α β)
    (z : α) {e : β} {v : α}
    (h : ∃ u : α, G.IsLink e u v ∧ G.edist z u < G.edist z v) :
    towardFartherVertex G z e = v := by
  classical
  have hex : ∃ w : α, ∃ u : α, G.IsLink e u w ∧ G.edist z u < G.edist z w := ⟨v, h⟩
  rw [towardFartherVertex, dite_eq_left hex]
  obtain ⟨u₁, hl₁, hlt₁⟩ := Classical.choose_spec hex
  obtain ⟨u₂, hl₂, hlt₂⟩ := h
  rcases hl₁.symm.left_eq_or_eq hl₂.symm with heq | heq
  · exact heq
  · have h' : G.IsLink e u₂ u₁ := by
      have hsym := hl₁.symm
      rw [heq] at hsym
      exact hsym
    have hu : u₁ = v := h'.right_unique hl₂
    have hlt_contra : G.edist z v < G.edist z v := by
      calc
        G.edist z v = G.edist z u₁ := by rw [hu]
        _ < G.edist z (Classical.choose hex) := hlt₁
        _ = G.edist z u₂ := by rw [heq]
        _ < G.edist z v := hlt₂
    exact absurd hlt_contra (lt_irrefl _)

private theorem layer_entropy_bound_aux {α : Type u} {β : Type v}
    (G : Graph α β) (x y : α) (hr : G.Reachable x y) (ht : 1 ≤ G.dist x y)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (d₀ dₜ : ℕ)
    (M : Fin (G.dist x y - 1) → ℕ)
    (hd₀ : towardDegree G y x ≤ d₀) (hdₜ : towardDegree G x y ≤ dₜ)
    (hM : ∀ (i : Fin (G.dist x y - 1)) (p : G.Walk x y) (hp : p.IsGeodesic),
      let v := walkVertex p ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      towardDegree G x v * towardDegree G y v ≤ M i)
    (hd₀_pos : 1 ≤ d₀) (hdₜ_pos : 1 ≤ dₜ) (hM_pos : ∀ i : Fin (G.dist x y - 1), 1 ≤ M i)
    {Ω E_Ω V_Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Finite E_Ω] [Finite V_Ω]
    [MeasurableSpace E_Ω] [DiscreteMeasurableSpace E_Ω]
    [MeasurableSpace V_Ω] [DiscreteMeasurableSpace V_Ω]
    (walkOf : Ω → G.Walk x y) (hwalkOf : ∀ p : Ω, (walkOf p).IsGeodesic)
    (hwalkOf_inj : Function.Injective walkOf)
    (valE : E_Ω → β) (hvalE_inj : Function.Injective valE)
    (valV : V_Ω → α) (hvalV_inj : Function.Injective valV)
    (toE : ∀ p : Ω, Fin (walkOf p).length → E_Ω)
    (htoE : ∀ (p : Ω) (k : Fin (walkOf p).length),
      valE (toE p k) = walkEdge (walkOf p) k)
    (toV : ∀ p : Ω, Fin ((walkOf p).length + 1) → V_Ω)
    (htoV : ∀ (p : Ω) (j : Fin ((walkOf p).length + 1)),
      valV (toV p j) = walkVertex (walkOf p) j)
    (fallbackV : V_Ω) :
    Fintype.card Ω ^ 2 ≤ d₀ * dₜ * ∏ i : Fin (G.dist x y - 1), M i := by
  classical
  let _ : Fintype E_Ω := Fintype.ofFinite E_Ω
  let _ : Fintype V_Ω := Fintype.ofFinite V_Ω
  let m : ℕ := G.dist x y - 1
  have hm : m + 1 = G.dist x y := by dsimp only [m]; omega
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hPprob : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hfin_yx : (towardEdgeSet G y x).Finite :=
    (hfin x hr.left_mem).subset (towardEdgeSet_subset_incidenceSet G y x)
  have hfin_xy : (towardEdgeSet G x y).Finite :=
    (hfin y hr.right_mem).subset (towardEdgeSet_subset_incidenceSet G x y)
  let E : Fin (m + 1) → Ω → E_Ω := fun k p ↦
    toE p (k.cast (hm.trans (hwalkOf p).length_eq_dist.symm))
  let X : Fin (m + 2) → Ω → V_Ω := fun j p ↦
    toV p (j.cast (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))
  have hE_meas : ∀ k : Fin (m + 1), AEMeasurable (E k) P := fun _ ↦
    Measurable.of_discrete.aemeasurable
  let Etuple : Ω → (Fin (m + 1) → E_Ω) := fun p k ↦ E k p
  have hEtuple_inj : Function.Injective Etuple := fun p q hpq ↦ by
    refine hwalkOf_inj (isGeodesic_eq_of_walkEdge_eq (hwalkOf p) (hwalkOf q) fun i ↦ ?_)
    have h := congrArg (fun f ↦ valE (f (i.cast hm.symm))) hpq
    dsimp only [Etuple, E] at h
    rw [htoE p _, htoE q _] at h
    simpa using h
  have hEnt_total : shannonEntropyRVReal Etuple P = Real.log (Fintype.card Ω : ℝ) := by
    have hmap : P.map Etuple = ((PMF.uniformFintype Ω).map Etuple).toMeasure :=
      PMF.toMeasure_map Etuple (PMF.uniformFintype Ω) Measurable.of_discrete
    rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_map_of_injective _ hEtuple_inj,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Ω)).mpr rfl]
  have h_fwd : shannonEntropyRVReal Etuple P ≤
      shannonEntropyRVReal (E 0) P +
        ∑ i : Fin m, condEntropyRVReal (E i.succ) (X i.castSucc.succ) P := by
    refine shannonEntropyRVReal_pi_fin_succ_le E (fun i ↦ X i.castSucc.succ) hE_meas fun i ↦ ?_
    let g : (∀ j : Fin i.succ.1, E_Ω) → V_Ω := fun t ↦
      let v := towardFartherVertex G x (valE (t (Fin.last i.1)))
      if hv : ∃ w : V_Ω, valV w = v then Classical.choose hv else fallbackV
    refine ⟨g, Measurable.of_discrete, ?_⟩
    funext p
    dsimp only [Function.comp_def, g]
    have hidx : (⟨(Fin.last i.1).1, (Fin.last i.1).isLt.trans i.succ.isLt⟩ :
        Fin (m + 1)) = i.castSucc := by
      ext
      rfl
    have hval_e : valE (E ⟨(Fin.last i.1).1, (Fin.last i.1).isLt.trans i.succ.isLt⟩ p) =
        walkEdge (walkOf p) (i.castSucc.cast (hm.trans (hwalkOf p).length_eq_dist.symm)) := by
      rw [hidx]
      exact htoE p (i.castSucc.cast (hm.trans (hwalkOf p).length_eq_dist.symm))
    have hemem : walkEdge (walkOf p)
        (i.castSucc.cast (hm.trans (hwalkOf p).length_eq_dist.symm)) ∈
        towardEdgeSet G x
          (walkVertex (walkOf p) (i.castSucc.succ.cast
            (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))) := by
      have h := walkEdge_mem_towardEdgeSet_left_of_isGeodesic (hwalkOf p)
        (i.castSucc.cast (hm.trans (hwalkOf p).length_eq_dist.symm))
      have hs : (i.castSucc.cast (hm.trans (hwalkOf p).length_eq_dist.symm)).succ =
          i.castSucc.succ.cast (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)) := by
        ext
        simp
      rwa [hs] at h
    have hv_eq : towardFartherVertex G x
        (walkEdge (walkOf p) (i.castSucc.cast (hm.trans (hwalkOf p).length_eq_dist.symm))) =
        walkVertex (walkOf p) (i.castSucc.succ.cast
          (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm))) := by
      refine towardFartherVertex_eq G x ?_
      obtain ⟨u, hl, hlt⟩ := (mem_towardEdgeSet_iff).mp hemem
      exact ⟨u, hl.symm, hlt⟩
    have hex : ∃ w : V_Ω, valV w = towardFartherVertex G x
        (valE (E ⟨(Fin.last i.1).1, (Fin.last i.1).isLt.trans i.succ.isLt⟩ p)) := by
      refine ⟨X i.castSucc.succ p, ?_⟩
      rw [hval_e, hv_eq]
      exact htoV p (i.castSucc.succ.cast
        (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))
    rw [dite_eq_left hex]
    refine hvalV_inj ?_
    rw [Classical.choose_spec hex, hval_e, hv_eq]
    exact (htoV p (i.castSucc.succ.cast
      (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))).symm
  let revEquiv : (Fin (m + 1) → E_Ω) ≃ᵐ (Fin (m + 1) → E_Ω) :=
    ⟨{ toFun := fun f k ↦ f k.rev
       invFun := fun f k ↦ f k.rev
       left_inv := fun f ↦ by funext k; simp
       right_inv := fun f ↦ by funext k; simp },
      Measurable.of_discrete, Measurable.of_discrete⟩
  let E' : Fin (m + 1) → Ω → E_Ω := fun k p ↦ E k.rev p
  have hE'_meas : ∀ k : Fin (m + 1), AEMeasurable (E' k) P := fun k ↦ hE_meas k.rev
  have h_bwd : shannonEntropyRVReal Etuple P ≤
      shannonEntropyRVReal (E (Fin.last m)) P +
        ∑ i : Fin m, condEntropyRVReal (E i.castSucc) (X i.castSucc.succ) P := by
    have hcomp : shannonEntropyRVReal Etuple P = shannonEntropyRVReal (fun p k ↦ E' k p) P := by
      have heq : (fun p k ↦ E' k p) = revEquiv ∘ Etuple := rfl
      rw [heq, shannonEntropyRVReal_comp_equiv revEquiv (AEMeasurable.of_eval hE_meas)]
    have hbound := shannonEntropyRVReal_pi_fin_succ_le E'
      (fun i ↦ X (Fin.revPerm i).castSucc.succ) hE'_meas fun i ↦ by
        let g : (∀ j : Fin i.succ.1, E_Ω) → V_Ω := fun t ↦
          let v := towardFartherVertex G y (valE (t (Fin.last i.1)))
          if hv : ∃ w : V_Ω, valV w = v then Classical.choose hv else fallbackV
        refine ⟨g, Measurable.of_discrete, ?_⟩
        funext p
        dsimp only [Function.comp_def, g]
        have hlast_rev : (⟨(Fin.last i.1).1,
            (Fin.last i.1).isLt.trans i.succ.isLt⟩ : Fin (m + 1)).rev =
            (Fin.revPerm i).succ := by
          ext
          simp [Fin.revPerm]
          omega
        have hval_e : valE (E' ⟨(Fin.last i.1).1, (Fin.last i.1).isLt.trans i.succ.isLt⟩ p) =
            walkEdge (walkOf p)
              ((Fin.revPerm i).succ.cast (hm.trans (hwalkOf p).length_eq_dist.symm)) := by
          dsimp only [E', E]
          rw [hlast_rev]
          exact htoE p ((Fin.revPerm i).succ.cast (hm.trans (hwalkOf p).length_eq_dist.symm))
        have hmem_e : walkEdge (walkOf p)
            ((Fin.revPerm i).succ.cast (hm.trans (hwalkOf p).length_eq_dist.symm)) ∈
            towardEdgeSet G y
              (walkVertex (walkOf p) ((Fin.revPerm i).castSucc.succ.cast
                (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))) := by
          have h := walkEdge_mem_towardEdgeSet_right_of_isGeodesic (hwalkOf p)
            ((Fin.revPerm i).succ.cast (hm.trans (hwalkOf p).length_eq_dist.symm))
          have hs :
              ((Fin.revPerm i).succ.cast (hm.trans (hwalkOf p).length_eq_dist.symm)).castSucc =
              (Fin.revPerm i).castSucc.succ.cast
                (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)) := by
            ext
            simp
          rwa [hs] at h
        have hv_eq : towardFartherVertex G y
            (walkEdge (walkOf p)
              ((Fin.revPerm i).succ.cast (hm.trans (hwalkOf p).length_eq_dist.symm))) =
            walkVertex (walkOf p) ((Fin.revPerm i).castSucc.succ.cast
              (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm))) := by
          refine towardFartherVertex_eq G y ?_
          obtain ⟨u, hl, hlt⟩ := (mem_towardEdgeSet_iff).mp hmem_e
          exact ⟨u, hl.symm, hlt⟩
        have hex : ∃ w : V_Ω, valV w = towardFartherVertex G y
            (valE (E' ⟨(Fin.last i.1).1, (Fin.last i.1).isLt.trans i.succ.isLt⟩ p)) := by
          refine ⟨X (Fin.revPerm i).castSucc.succ p, ?_⟩
          rw [hval_e, hv_eq]
          exact htoV p ((Fin.revPerm i).castSucc.succ.cast
            (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))
        rw [dite_eq_left hex]
        refine hvalV_inj ?_
        rw [Classical.choose_spec hex, hval_e, hv_eq]
        exact (htoV p ((Fin.revPerm i).castSucc.succ.cast
          (congrArg (· + 1) (hm.trans (hwalkOf p).length_eq_dist.symm)))).symm
    have h0rev : E' 0 = E (Fin.last m) := by
      funext p
      dsimp only [E']
      simp
    have hsum_rev :
        ∑ i : Fin m, condEntropyRVReal (E' i.succ) (X (Fin.revPerm i).castSucc.succ) P =
          ∑ i : Fin m, condEntropyRVReal (E i.castSucc) (X i.castSucc.succ) P := by
      rw [← Equiv.sum_comp (Fin.revPerm : Fin m ≃ Fin m)
        fun i ↦ condEntropyRVReal (E' i.succ) (X (Fin.revPerm i).castSucc.succ) P]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrev_idx : ((Fin.revPerm i).succ).rev = i.castSucc := by
        ext
        simp [Fin.revPerm]
        omega
      have hrev_rev : Fin.revPerm (Fin.revPerm i) = i := Fin.revPerm.symm_apply_apply i
      have hE'_eq : E' (Fin.revPerm i).succ = E i.castSucc := by
        funext p
        dsimp only [E']
        rw [hrev_idx]
      rw [hE'_eq, hrev_rev]
    rw [← hcomp, h0rev, hsum_rev] at hbound
    exact hbound
  let S₀ : Finset E_Ω := Finset.univ.filter fun e : E_Ω ↦ valE e ∈ towardEdgeSet G y x
  have hS₀_bound : shannonEntropyRVReal (E 0) P ≤ Real.log (d₀ : ℝ) := by
    have hcard : S₀.card ≤ d₀ := by
      have hinj : Set.InjOn valE (S₀ : Set E_Ω) := hvalE_inj.injOn
      have himg : valE '' (S₀ : Set E_Ω) ⊆ towardEdgeSet G y x := by
        rintro b ⟨e, he, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
      exact ((Set.ncard_le_ncard himg hfin_yx).trans_eq (towardDegree_def G y x).symm).trans hd₀
    refine shannonEntropyRVReal_le_log (hE_meas 0) S₀ (fun p ↦ ?_) hcard
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    dsimp only [E]
    rw [htoE p _]
    have h0eq :
        ((0 : Fin (m + 1)).cast (hm.trans (hwalkOf p).length_eq_dist.symm)).castSucc = 0 := rfl
    have h := walkEdge_mem_towardEdgeSet_right_of_isGeodesic (hwalkOf p)
      ((0 : Fin (m + 1)).cast (hm.trans (hwalkOf p).length_eq_dist.symm))
    rwa [h0eq, walkVertex_zero] at h
  let Sₜ : Finset E_Ω := Finset.univ.filter fun e : E_Ω ↦ valE e ∈ towardEdgeSet G x y
  have hSₜ_bound : shannonEntropyRVReal (E (Fin.last m)) P ≤ Real.log (dₜ : ℝ) := by
    have hcard : Sₜ.card ≤ dₜ := by
      have hinj : Set.InjOn valE (Sₜ : Set E_Ω) := hvalE_inj.injOn
      have himg : valE '' (Sₜ : Set E_Ω) ⊆ towardEdgeSet G x y := by
        rintro b ⟨e, he, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
      exact ((Set.ncard_le_ncard himg hfin_xy).trans_eq (towardDegree_def G x y).symm).trans hdₜ
    refine shannonEntropyRVReal_le_log (hE_meas (Fin.last m)) Sₜ (fun p ↦ ?_) hcard
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    dsimp only [E]
    rw [htoE p _]
    have h := walkEdge_mem_towardEdgeSet_left_of_isGeodesic (hwalkOf p)
      ((Fin.last m).cast (hm.trans (hwalkOf p).length_eq_dist.symm))
    have hsucc : ((Fin.last m).cast (hm.trans (hwalkOf p).length_eq_dist.symm)).succ =
        Fin.last (walkOf p).length := by
      ext
      simp [hm, (hwalkOf p).length_eq_dist]
    rw [hsucc, walkVertex_last] at h
    exact h
  have hmid_bound : ∀ i : Fin m,
      condEntropyRVReal (E i.castSucc) (X i.castSucc.succ) P +
        condEntropyRVReal (E i.succ) (X i.castSucc.succ) P ≤ Real.log (M i : ℝ) := fun i ↦ by
    let S₁ : V_Ω → Finset E_Ω := fun v ↦
      Finset.univ.filter fun e : E_Ω ↦ valE e ∈ towardEdgeSet G x (valV v)
    let S₂ : V_Ω → Finset E_Ω := fun v ↦
      Finset.univ.filter fun e : E_Ω ↦ valE e ∈ towardEdgeSet G y (valV v)
    refine condEntropyRVReal_add_condEntropyRVReal_le_log (hE_meas i.castSucc) (hE_meas i.succ)
      (Measurable.of_discrete.aemeasurable) S₁ S₂ fun v hv ↦ ?_
    have hne : (X i.castSucc.succ ⁻¹' {v}).Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun h ↦ hv (by rw [h, measure_empty])
    obtain ⟨p, hpv⟩ := hne
    have hpv' : X i.castSucc.succ p = v := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hpv)
    have hv_eq : valV v = walkVertex (walkOf p)
        ⟨i.1 + 1, by rw [(hwalkOf p).length_eq_dist]; omega⟩ := by
      rw [← hpv']
      exact htoV p _
    have hv_V : valV v ∈ V(G) := by
      rw [hv_eq]
      exact walkVertex_mem_vertexSet (walkOf p) hr.left_mem _
    have hfin_xv : (towardEdgeSet G x (valV v)).Finite :=
      (hfin (valV v) hv_V).subset (towardEdgeSet_subset_incidenceSet G x (valV v))
    have hfin_yv : (towardEdgeSet G y (valV v)).Finite :=
      (hfin (valV v) hv_V).subset (towardEdgeSet_subset_incidenceSet G y (valV v))
    have hcard1 : (S₁ v).card ≤ towardDegree G x (valV v) := by
      have hinj : Set.InjOn valE (S₁ v : Set E_Ω) := hvalE_inj.injOn
      have himg : valE '' (S₁ v : Set E_Ω) ⊆ towardEdgeSet G x (valV v) := by
        rintro b ⟨e, he, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
      exact (Set.ncard_le_ncard himg hfin_xv).trans_eq (towardDegree_def G x (valV v)).symm
    have hcard2 : (S₂ v).card ≤ towardDegree G y (valV v) := by
      have hinj : Set.InjOn valE (S₂ v : Set E_Ω) := hvalE_inj.injOn
      have himg : valE '' (S₂ v : Set E_Ω) ⊆ towardEdgeSet G y (valV v) := by
        rintro b ⟨e, he, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
      exact (Set.ncard_le_ncard himg hfin_yv).trans_eq (towardDegree_def G y (valV v)).symm
    refine ⟨fun q hqv ↦ ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · dsimp only [E]
      rw [htoE q _]
      have h := walkEdge_mem_towardEdgeSet_left_of_isGeodesic (hwalkOf q)
        (i.castSucc.cast (hm.trans (hwalkOf q).length_eq_dist.symm))
      have hvq : valV v = walkVertex (walkOf q)
          (i.castSucc.succ.cast
            (congrArg (· + 1) (hm.trans (hwalkOf q).length_eq_dist.symm))) := by
        rw [← hqv]
        exact htoV q _
      have hs : (i.castSucc.cast (hm.trans (hwalkOf q).length_eq_dist.symm)).succ =
          i.castSucc.succ.cast (congrArg (· + 1) (hm.trans (hwalkOf q).length_eq_dist.symm)) := by
        ext
        simp
      rw [hvq, ← hs]
      exact h
    · dsimp only [E]
      rw [htoE q _]
      have h := walkEdge_mem_towardEdgeSet_right_of_isGeodesic (hwalkOf q)
        (i.succ.cast (hm.trans (hwalkOf q).length_eq_dist.symm))
      have hvq : valV v = walkVertex (walkOf q)
          (i.castSucc.succ.cast
            (congrArg (· + 1) (hm.trans (hwalkOf q).length_eq_dist.symm))) := by
        rw [← hqv]
        exact htoV q _
      have hs : (i.succ.cast (hm.trans (hwalkOf q).length_eq_dist.symm)).castSucc =
          i.castSucc.succ.cast (congrArg (· + 1) (hm.trans (hwalkOf q).length_eq_dist.symm)) := by
        ext
        simp
      rw [hvq, ← hs]
      exact h
    · exact (Nat.mul_le_mul hcard1 hcard2).trans
        (by rw [hv_eq]; exact hM i (walkOf p) (hwalkOf p))
  have h2ent : 2 * Real.log (Fintype.card Ω : ℝ) ≤
      Real.log (d₀ : ℝ) + Real.log (dₜ : ℝ) + ∑ i : Fin m, Real.log (M i : ℝ) := by
    have hsum_add :
        ∑ i : Fin m, condEntropyRVReal (E i.succ) (X i.castSucc.succ) P +
          ∑ i : Fin m, condEntropyRVReal (E i.castSucc) (X i.castSucc.succ) P =
        ∑ i : Fin m, (condEntropyRVReal (E i.castSucc) (X i.castSucc.succ) P +
          condEntropyRVReal (E i.succ) (X i.castSucc.succ) P) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ add_comm _ _
    have hadd := add_le_add h_fwd h_bwd
    rw [hEnt_total] at hadd
    have hmid_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmid_bound i
    linarith
  have hprod_ne : ∀ i ∈ (Finset.univ : Finset (Fin m)), (M i : ℝ) ≠ 0 := fun i _ ↦
    (Nat.cast_pos.2 (hM_pos i)).ne'
  have hlog_rhs :
      Real.log (d₀ : ℝ) + Real.log (dₜ : ℝ) + ∑ i : Fin m, Real.log (M i : ℝ) =
        Real.log ((d₀ * dₜ * ∏ i : Fin m, M i : ℕ) : ℝ) := by
    rw [← Real.log_prod hprod_ne,
      ← Real.log_mul (Nat.cast_pos.2 hd₀_pos).ne' (Nat.cast_pos.2 hdₜ_pos).ne',
      ← Real.log_mul (mul_pos (Nat.cast_pos.2 hd₀_pos) (Nat.cast_pos.2 hdₜ_pos)).ne'
        (Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (hM_pos i)).ne']
    push_cast
    rfl
  have hlog_lhs : 2 * Real.log (Fintype.card Ω : ℝ) =
      Real.log ((Fintype.card Ω ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hpow_pos : (0 : ℝ) < (Fintype.card Ω ^ 2 : ℕ) := by
    exact_mod_cast Nat.pow_pos Fintype.card_pos
  have hrhs_pos : (0 : ℝ) < (d₀ * dₜ * ∏ i : Fin m, M i : ℕ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hd₀_pos hdₜ_pos)
      (Finset.prod_pos fun i _ ↦ hM_pos i)
  rw [hlog_lhs, hlog_rhs, Real.log_le_log_iff hpow_pos hrhs_pos] at h2ent
  exact Nat.cast_le.mp h2ent

/-- **General layer-product entropy bound**: if `x` and `y` are reachable at distance `t ≥ 1` in a
locally finite multigraph `G`, and `deg_x(v) * deg_y(v) ≤ M i` for every vertex `v` at step
`i + 1` on a shortest `x`-`y` path (with `deg_y(x) ≤ d₀` and `deg_x(y) ≤ dₜ`), then
`n_G(x, y)^2 ≤ d₀ * dₜ * ∏ i, M i`. -/
theorem counting_shortest_paths_of_layer_prod_le {α : Type u} {β : Type v}
    (G : Graph α β) (x y : α) (hr : G.Reachable x y) (ht : 1 ≤ G.dist x y)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (d₀ dₜ : ℕ)
    (M : Fin (G.dist x y - 1) → ℕ)
    (hd₀ : towardDegree G y x ≤ d₀) (hdₜ : towardDegree G x y ≤ dₜ)
    (hM : ∀ (i : Fin (G.dist x y - 1)) (p : G.Walk x y) (hp : p.IsGeodesic),
      let v := walkVertex p ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      towardDegree G x v * towardDegree G y v ≤ M i) :
    shortestPathCount G x y ^ 2 ≤ d₀ * dₜ * ∏ i : Fin (G.dist x y - 1), M i := by
  classical
  obtain ⟨p₀, hp₀⟩ := hr.exists_isGeodesic
  have hfin_yx : (towardEdgeSet G y x).Finite :=
    (hfin x hr.left_mem).subset (towardEdgeSet_subset_incidenceSet G y x)
  have hfin_xy : (towardEdgeSet G x y).Finite :=
    (hfin y hr.right_mem).subset (towardEdgeSet_subset_incidenceSet G x y)
  have hd₀_pos : 1 ≤ d₀ := by
    have hmem0 : walkEdge p₀ ⟨0, by rw [hp₀.length_eq_dist]; omega⟩ ∈ towardEdgeSet G y x := by
      have h0eq : (⟨0, by rw [hp₀.length_eq_dist]; omega⟩ : Fin p₀.length).castSucc = 0 := rfl
      have h := walkEdge_mem_towardEdgeSet_right_of_isGeodesic hp₀
        ⟨0, by rw [hp₀.length_eq_dist]; omega⟩
      rwa [h0eq, walkVertex_zero] at h
    have hpos : 0 < towardDegree G y x := by
      rw [towardDegree_def]
      exact (Set.ncard_pos hfin_yx).2 ⟨_, hmem0⟩
    omega
  have hdₜ_pos : 1 ≤ dₜ := by
    have hmemt : walkEdge p₀ ⟨G.dist x y - 1, by rw [hp₀.length_eq_dist]; omega⟩ ∈
        towardEdgeSet G x y := by
      have hlast : (⟨G.dist x y - 1, by rw [hp₀.length_eq_dist]; omega⟩ :
          Fin p₀.length).succ = Fin.last p₀.length := by
        ext
        simp [hp₀.length_eq_dist]
        omega
      have h := walkEdge_mem_towardEdgeSet_left_of_isGeodesic hp₀
        ⟨G.dist x y - 1, by rw [hp₀.length_eq_dist]; omega⟩
      rwa [hlast, walkVertex_last] at h
    have hpos : 0 < towardDegree G x y := by
      rw [towardDegree_def]
      exact (Set.ncard_pos hfin_xy).2 ⟨_, hmemt⟩
    omega
  have hM_pos : ∀ i : Fin (G.dist x y - 1), 1 ≤ M i := fun i ↦ by
    let v := walkVertex p₀ ⟨i.1 + 1, by rw [hp₀.length_eq_dist]; omega⟩
    have hv : v ∈ V(G) := walkVertex_mem_vertexSet p₀ hr.left_mem _
    have hfin_xv : (towardEdgeSet G x v).Finite :=
      (hfin v hv).subset (towardEdgeSet_subset_incidenceSet G x v)
    have hfin_yv : (towardEdgeSet G y v).Finite :=
      (hfin v hv).subset (towardEdgeSet_subset_incidenceSet G y v)
    have hmem_x : walkEdge p₀ ⟨i.1, by rw [hp₀.length_eq_dist]; omega⟩ ∈ towardEdgeSet G x v :=
      walkEdge_mem_towardEdgeSet_left_of_isGeodesic hp₀ ⟨i.1, by rw [hp₀.length_eq_dist]; omega⟩
    have hmem_y : walkEdge p₀ ⟨i.1 + 1, by rw [hp₀.length_eq_dist]; omega⟩ ∈
        towardEdgeSet G y v :=
      walkEdge_mem_towardEdgeSet_right_of_isGeodesic hp₀
        ⟨i.1 + 1, by rw [hp₀.length_eq_dist]; omega⟩
    have hpx : 0 < towardDegree G x v := by
      rw [towardDegree_def]; exact (Set.ncard_pos hfin_xv).2 ⟨_, hmem_x⟩
    have hpy : 0 < towardDegree G y v := by
      rw [towardDegree_def]; exact (Set.ncard_pos hfin_yv).2 ⟨_, hmem_y⟩
    have hbound := hM i p₀ hp₀
    have hmul : 1 ≤ towardDegree G x v * towardDegree G y v := Nat.mul_pos hpx hpy
    exact hmul.trans hbound
  let Ω := {p : G.Walk x y // p.IsGeodesic}
  have hΩfin : ({p : G.Walk x y | p.IsGeodesic}).Finite := Graph.Walk.finite_isGeodesic G hfin x y
  let _ : Fintype Ω := hΩfin.fintype
  have _ : Nonempty Ω := ⟨⟨p₀, hp₀⟩⟩
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have hcardΩ : Fintype.card Ω = shortestPathCount G x y := by
    rw [shortestPathCount_def, shortestPathSet_def, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
    rfl
  let edgeFinset : Finset β := Finset.univ.biUnion fun p : Ω ↦ p.1.edges.toFinset
  let vertFinset : Finset α := Finset.univ.biUnion fun p : Ω ↦ p.1.support.toFinset
  let E_Ω := {e : β // e ∈ edgeFinset}
  let V_Ω := {v : α // v ∈ vertFinset}
  let _ : MeasurableSpace E_Ω := ⊤
  have _ : DiscreteMeasurableSpace E_Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace V_Ω := ⊤
  have _ : DiscreteMeasurableSpace V_Ω := ⟨fun _ ↦ trivial⟩
  have hedge_mem : ∀ (p : Ω) (k : Fin p.1.length), walkEdge p.1 k ∈ edgeFinset := fun p k ↦ by
    refine Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, List.mem_toFinset.2 ?_⟩
    rw [walkEdge_def]
    exact List.getElem_mem _
  have hvert_mem : ∀ (p : Ω) (j : Fin (p.1.length + 1)), walkVertex p.1 j ∈ vertFinset :=
    fun p j ↦ by
      refine Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, List.mem_toFinset.2 ?_⟩
      exact walkVertex_mem_support p.1 j
  rw [← hcardΩ]
  exact layer_entropy_bound_aux G x y hr ht hfin d₀ dₜ M hd₀ hdₜ hM hd₀_pos hdₜ_pos hM_pos
    (Ω := Ω) (E_Ω := E_Ω) (V_Ω := V_Ω)
    Subtype.val Subtype.property Subtype.val_injective
    Subtype.val Subtype.val_injective Subtype.val Subtype.val_injective
    (fun p k ↦ ⟨walkEdge p.1 k, hedge_mem p k⟩) (fun _ _ ↦ rfl)
    (fun p j ↦ ⟨walkVertex p.1 j, hvert_mem p j⟩) (fun _ _ ↦ rfl)
    ⟨walkVertex p₀ 0, hvert_mem ⟨p₀, hp₀⟩ 0⟩

end GeneralLayerBound

section Theorem1AndAbstractBound

/-- If `y` is not reachable from `x`, there are `0` shortest `x`-`y` paths. -/
theorem counting_shortest_paths_unreachable {α : Type u} {β : Type v} (G : Graph α β)
    {x y : α} (h : ¬ G.Reachable x y) : shortestPathCount G x y = 0 := by
  rw [shortestPathCount_def, shortestPathSet_def]
  have hempty : {p : G.Walk x y | p.IsGeodesic} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hp ↦ h hp.reachable
  rw [hempty, Set.ncard_empty]

/-- There is at most `1` shortest walk from `x` to `x`. -/
theorem shortestPathCount_self_le_one {α : Type u} {β : Type v} (G : Graph α β) (x : α) :
    shortestPathCount G x x ≤ 1 := by
  rw [shortestPathCount_def, shortestPathSet_def]
  have hsub : {p : G.Walk x x | p.IsGeodesic} ⊆ ({.nil} : Set (G.Walk x x)) := by
    intro p hp
    have hlen : p.length = 0 := hp.length_eq_dist.trans (Graph.dist_self x)
    cases p with
    | nil => simp
    | cons e h p' => simp at hlen
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- At `t = 0`, `theorem1Bound Δ 0 ≥ 2` whenever `2 ≤ Δ`. -/
theorem theorem1Bound_zero_ge_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (2 : ℝ) ≤ theorem1Bound Δ 0 := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hfc_pos : 0 < floorCeilProd Δ := by
    rw [floorCeilProd_def]
    exact Nat.mul_pos (by omega) (by omega)
  have hfc_rpos : (0 : ℝ) < floorCeilProd Δ := Nat.cast_pos.mpr hfc_pos
  have hexp : (((0 : ℕ) : ℝ) - 1) / 2 ≤ 0 := by norm_num
  have hrpow := Real.rpow_le_rpow_of_nonpos hfc_rpos (floorCeilProd_le_sq_half Δ) hexp
  have hrhs : (((Δ : ℝ) / 2) ^ 2) ^ ((((0 : ℕ) : ℝ) - 1) / 2) = 2 / (Δ : ℝ) := by
    rw [← Real.rpow_natCast ((Δ : ℝ) / 2) 2, ← Real.rpow_mul (by positivity)]
    have hmul : ((2 : ℕ) : ℝ) * ((((0 : ℕ) : ℝ) - 1) / 2) = -1 := by norm_num
    rw [hmul, Real.rpow_neg_one, inv_div]
  rw [hrhs] at hrpow
  rw [theorem1Bound_def]
  calc (2 : ℝ) = (Δ : ℝ) * (2 / (Δ : ℝ)) := by field_simp
    _ ≤ (Δ : ℝ) * (floorCeilProd Δ : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_left hrpow hΔpos.le

/-- Squared form of Theorem 1 in a bounded-degree multigraph whenever `1 ≤ Δ ∨ x ≠ y`. -/
theorem counting_shortest_paths_sq_le {α : Type u} {β : Type v} (G : Graph α β) (Δ : ℕ)
    (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) {x y : α} (h : 1 ≤ Δ ∨ x ≠ y) :
    shortestPathCount G x y ^ 2 ≤ Δ ^ 2 * (floorCeilProd Δ) ^ (G.dist x y - 1) := by
  by_cases hxy : x = y
  · subst hxy
    have hΔ : 1 ≤ Δ := h.resolve_right (fun hne ↦ hne rfl)
    have h1 : shortestPathCount G x x ≤ 1 := shortestPathCount_self_le_one G x
    have hpow : shortestPathCount G x x ^ 2 ≤ 1 := by
      calc shortestPathCount G x x ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 1 := by norm_num
    rw [Graph.dist_self, Nat.zero_sub, pow_zero, mul_one]
    exact hpow.trans (Nat.one_le_pow 2 Δ hΔ)
  · by_cases hr : G.Reachable x y
    · have ht : 1 ≤ G.dist x y := hr.pos_dist_of_ne hxy
      have hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite := fun v hv ↦
        (Graph.finite_incidenceSet_iff_eDegree_lt_top G v).mpr
          (lt_of_le_of_lt (hdeg v hv) (ENat.natCast_lt_top Δ))
      have hdeg_le : ∀ v ∈ V(G), G.degree v ≤ Δ := fun v hv ↦ by
        have he : (G.degree v : ℕ∞) ≤ (Δ : ℕ∞) := by
          rw [Graph.cast_degree_eq (hfin v hv)]
          exact hdeg v hv
        exact Nat.cast_le.mp he
      have hd₀ : towardDegree G y x ≤ Δ := by
        have hadd : G.edist x x + G.edist x y = G.edist x y := by
          rw [Graph.edist_self hr.left_mem, zero_add]
        have hle := towardDegree_add_towardDegree_le hr hadd (hfin x hr.left_mem)
        exact le_add_self.trans (hle.trans (hdeg_le x hr.left_mem))
      have hdₜ : towardDegree G x y ≤ Δ := by
        have hadd : G.edist x y + G.edist y y = G.edist x y := by
          rw [Graph.edist_self hr.right_mem, add_zero]
        have hle := towardDegree_add_towardDegree_le hr hadd (hfin y hr.right_mem)
        exact le_self_add.trans (hle.trans (hdeg_le y hr.right_mem))
      have hM : ∀ (i : Fin (G.dist x y - 1)) (p : G.Walk x y) (hp : p.IsGeodesic),
          let v := walkVertex p ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
          towardDegree G x v * towardDegree G y v ≤ floorCeilProd Δ := fun i p hp ↦ by
        intro v
        have hv : v ∈ V(G) := walkVertex_mem_vertexSet p hr.left_mem _
        have hadd :=
          edist_walkVertex_add_of_isGeodesic hp ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
        have hsum : towardDegree G x v + towardDegree G y v ≤ Δ :=
          (towardDegree_add_towardDegree_le hr hadd (hfin v hv)).trans (hdeg_le v hv)
        exact mul_le_floorCeilProd hsum
      have hbound := counting_shortest_paths_of_layer_prod_le G x y hr ht hfin Δ Δ
        (fun _ ↦ floorCeilProd Δ) hd₀ hdₜ hM
      simpa [sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hbound
    · rw [counting_shortest_paths_unreachable G hr]
      simp

/-- **Theorem 1** (`arXiv:2311.10014`, `main.tex:89-92`): in a multigraph of maximum degree at
most `Δ`, the number of shortest paths between vertices `x, y` at distance `t` satisfies
`n_G(x, y) ≤ Δ * (⌊Δ / 2⌋ * ⌈Δ / 2⌉)^((t - 1) / 2)` whenever `2 ≤ Δ ∨ x ≠ y`. -/
theorem counting_shortest_paths {α : Type u} {β : Type v} (G : Graph α β) (Δ : ℕ)
    (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) {x y : α} (h : 2 ≤ Δ ∨ x ≠ y) :
    (shortestPathCount G x y : ℝ) ≤ theorem1Bound Δ (G.dist x y) := by
  by_cases hxy : x = y
  · subst hxy
    have hΔ : 2 ≤ Δ := h.resolve_right (fun hne ↦ hne rfl)
    have h1 : (shortestPathCount G x x : ℝ) ≤ 1 := by
      exact_mod_cast shortestPathCount_self_le_one G x
    have h2 : (2 : ℝ) ≤ theorem1Bound Δ 0 := theorem1Bound_zero_ge_two hΔ
    rw [Graph.dist_self]
    linarith
  · by_cases hr : G.Reachable x y
    · have ht : 1 ≤ G.dist x y := hr.pos_dist_of_ne hxy
      have hsq := counting_shortest_paths_sq_le G Δ hdeg (Or.inr hxy)
      have hsq_real : (shortestPathCount G x y : ℝ) ^ 2 ≤
          (Δ : ℝ) ^ 2 * (floorCeilProd Δ : ℝ) ^ (G.dist x y - 1) := by
        exact_mod_cast hsq
      have hthm_sq : (theorem1Bound Δ (G.dist x y)) ^ 2 =
          (Δ : ℝ) ^ 2 * (floorCeilProd Δ : ℝ) ^ (G.dist x y - 1) := by
        rw [theorem1Bound_def, mul_pow, ← Real.rpow_natCast ((floorCeilProd Δ : ℝ) ^ _) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        have hexp : (((G.dist x y : ℝ) - 1) / 2) * (2 : ℕ) = ((G.dist x y - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub ht]
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      have hnn : 0 ≤ theorem1Bound Δ (G.dist x y) := by
        rw [theorem1Bound_def]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      nlinarith [sq_nonneg ((shortestPathCount G x y : ℝ) - theorem1Bound Δ (G.dist x y)),
        hsq_real, hthm_sq]
    · rw [counting_shortest_paths_unreachable G hr, Nat.cast_zero, theorem1Bound_def]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **Abstract bound** (`arXiv:2311.10014`, `main.tex:81`): for any multigraph of maximum degree
at most `Δ` and any vertices `x, y`, `n_G(x, y) ≤ 2 * (Δ / 2)^(d_G(x, y))`. -/
theorem counting_shortest_paths_abstract {α : Type u} {β : Type v} (G : Graph α β) (Δ : ℕ)
    (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) (x y : α) :
    (shortestPathCount G x y : ℝ) ≤ abstractBound Δ (G.dist x y) := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : (shortestPathCount G x x : ℝ) ≤ 1 := by
      exact_mod_cast shortestPathCount_self_le_one G x
    rw [Graph.dist_self, abstractBound_def, pow_zero, mul_one]
    linarith
  · by_cases hr : G.Reachable x y
    · have ht : 1 ≤ G.dist x y := hr.pos_dist_of_ne hxy
      exact (counting_shortest_paths G Δ hdeg (Or.inr hxy)).trans
        (theorem1Bound_le_abstractBound ht)
    · rw [counting_shortest_paths_unreachable G hr, Nat.cast_zero, abstractBound_def]
      positivity

end Theorem1AndAbstractBound

section ErrataCounterexamples

/-- Counterexample at `t = 0` (`x = y`) and `Δ = 0`: the single-vertex edgeless graph has
`n_G((), ()) = 1`, whereas `theorem1Bound 0 0 = 0`. -/
theorem exists_theorem1Bound_lt_self_delta_zero :
    ∃ (G : Graph Unit Empty) (x : Unit),
      (∀ v ∈ V(G), G.eDegree v ≤ (0 : ℕ∞)) ∧
      shortestPathCount G x x = 1 ∧
      theorem1Bound 0 (G.dist x x) < (shortestPathCount G x x : ℝ) := by
  let G : Graph Unit Empty := Graph.noEdge ({()} : Set Unit) Empty
  refine ⟨G, (), fun v _ ↦ by simp [G], ?_, ?_⟩
  · have hset : shortestPathSet G () () = {.nil} := by
      ext p
      rw [mem_shortestPathSet_iff]
      constructor
      · intro hp
        have hlen : p.length = 0 := hp.length_eq_dist.trans (Graph.dist_self ())
        cases p with
        | nil => rfl
        | cons e h p' => simp at hlen
      · rintro rfl
        exact Graph.Walk.isGeodesic_nil_iff.mpr (by simp [G])
    rw [shortestPathCount_def, hset, Set.ncard_singleton]
  · have hset : shortestPathSet G () () = {.nil} := by
      ext p
      rw [mem_shortestPathSet_iff]
      constructor
      · intro hp
        have hlen : p.length = 0 := hp.length_eq_dist.trans (Graph.dist_self ())
        cases p with
        | nil => rfl
        | cons e h p' => simp at hlen
      · rintro rfl
        exact Graph.Walk.isGeodesic_nil_iff.mpr (by simp [G])
    rw [shortestPathCount_def, hset, Set.ncard_singleton, Graph.dist_self, theorem1Bound_def]
    simp

/-- Counterexample at `t = 0` (`x = y`) and `Δ = 1`: on `K₂`, `n_G(0, 0) = 1`, whereas
`theorem1Bound 1 0 = 0`. -/
theorem exists_theorem1Bound_lt_self_delta_one :
    ∃ (G : Graph (Fin 2) (Sym2 (Fin 2))) (x : Fin 2),
      (∀ v ∈ V(G), G.eDegree v ≤ (1 : ℕ∞)) ∧
      shortestPathCount G x x = 1 ∧
      theorem1Bound 1 (G.dist x x) < (shortestPathCount G x x : ℝ) := by
  let G : Graph (Fin 2) (Sym2 (Fin 2)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  have hcount : shortestPathCount G 0 0 = 1 := by
    have hset : shortestPathSet G 0 0 = {.nil} := by
      ext p
      rw [mem_shortestPathSet_iff]
      constructor
      · intro hp
        have hlen : p.length = 0 := hp.length_eq_dist.trans (Graph.dist_self 0)
        cases p with
        | nil => rfl
        | cons e h p' => simp at hlen
      · rintro rfl
        exact Graph.Walk.isGeodesic_nil_iff.mpr (by simp [G])
    rw [shortestPathCount_def, hset, Set.ncard_singleton]
  refine ⟨G, 0, fun v _ ↦ ?_, hcount, ?_⟩
  · have hfin : (G.incidenceSet v).Finite := Set.toFinite _
    rw [← Graph.cast_degree_eq hfin]
    have hdeg : G.degree v = (⊤ : SimpleGraph (Fin 2)).degree v :=
      Graph.degree_ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) v
    have htop : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
      fin_cases v <;> decide
    rw [hdeg, htop]
    simp
  · rw [hcount, Graph.dist_self, theorem1Bound_def]
    have hexp : (((0 : ℝ) - 1) / 2) ≠ 0 := by norm_num
    rw [floorCeilProd_two_mul_add_one 0, zero_mul, Nat.cast_zero, Real.zero_rpow hexp, mul_zero]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2311_10014

end
