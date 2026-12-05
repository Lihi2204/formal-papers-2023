/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxin Ma, Hongliang Lu, "A
   characterization on orientations of graphs avoiding given lists on out-degrees",
   arXiv:2310.15650, https://arxiv.org/abs/2310.15650v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15650/README.md.
-/

public import Papers.arxiv_2310_15650.ParityTrace

/-!
# Section 3: Main Parity-Trace Characterization

This module formalizes Theorem `\label{main}` of Xinxin Ma and Hongliang Lu, *A characterization
on orientations of graphs avoiding given lists on out-degrees* (`arXiv:2310.15650v1`):

* `theorem_main` (`\label{main}`, `L126-128`, `L237-293`): for a dense pair `(G, H)` on a finite
  loopless multigraph `G`, there exists an `H`-orientation of `G` if and only if there is no parity
  trace satisfying `|V^1| ≢ e(G) [MOD 2]`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Equations `\label{family}` (`L277`), `\label{parity}` (`L117`), `\label{reason}` (`L284`),
  and Theorem `\label{main}` (`L126-128`, `L237-293`): `theorem_main`.

## Formalization Notes

None.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

section MainTheoremSection

variable {α : Type u} {β : Type v} {G : Graph α β}

private def IsGoodStepPrefix (G : Graph α β) [Fintype E(G)]
    (H : V(G) → Set ℕ) (steps : List (V(G) × Bool)) : Prop :=
  (steps.map Prod.fst).Nodup ∧
  (∀ v ∈ steps.map Prod.fst, v ∉ V1Init G H ∪ V2Init G H) ∧
  ∀ (i : ℕ) (hi : i < steps.length),
    let prev := traceSets (V1Init G H) (V2Init G H) (steps.take i)
    let l := lowerCount G prev.1 prev.2 steps[i].1
    let u := upperBound G prev.1 prev.2 steps[i].1
    feasibleOutDegrees G H steps[i].1 =
      {m ∈ Set.Icc l u | if steps[i].2 then Even m else Odd m}

private lemma isGoodStepPrefix_step_parity [Fintype E(G)]
    {H : V(G) → Set ℕ} (hno : ¬ HasHOrientation G H) {steps : List (V(G) × Bool)}
    (hg : IsGoodStepPrefix G H steps) :
    ∀ (i : ℕ) (hi : i < steps.length),
      let prev := traceSets (V1Init G H) (V2Init G H) (steps.take i)
      let l := lowerCount G prev.1 prev.2 steps[i].1
      let u := upperBound G prev.1 prev.2 steps[i].1
      ∀ m ∈ Set.Icc l u ∩ H steps[i].1, if steps[i].2 then Odd m else Even m := by
  intro i hi prev l u m ⟨hm_lu, hm_H⟩
  have heq := hg.2.2 i hi
  have hm_notD : m ∉ feasibleOutDegrees G H steps[i].1 := by
    intro hmD
    exact hno ((observation_ob1_ii G H steps[i].1).mpr ⟨m, hmD, hm_H⟩)
  have hm_par : ¬ (if steps[i].2 then Even m else Odd m) :=
    fun hp ↦ hm_notD (by rw [heq]; exact ⟨hm_lu, hp⟩)
  cases hb : steps[i].2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm_par ⊢
    exact Nat.not_odd_iff_even.mp hm_par
  · simp only [hb, ↓reduceIte] at hm_par ⊢
    exact Nat.not_even_iff_odd.mp hm_par

private lemma extend_good_prefix [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) (hno : ¬ HasHOrientation G H)
    (steps : List (V(G) × Bool)) (hg : IsGoodStepPrefix G H steps)
    (hne_univ : (traceSets (V1Init G H) (V2Init G H) steps).1 ∪
      (traceSets (V1Init G H) (V2Init G H) steps).2 ≠ Set.univ) :
    ∃ (x : V(G)) (b : Bool),
      x ∉ (traceSets (V1Init G H) (V2Init G H) steps).1 ∪
        (traceSets (V1Init G H) (V2Init G H) steps).2 ∧
      IsGoodStepPrefix G H (steps ++ [(x, b)]) := by
  classical
  let V1 := (traceSets (V1Init G H) (V2Init G H) steps).1
  let V2 := (traceSets (V1Init G H) (V2Init G H) steps).2
  let U : Set V(G) := (V1 ∪ V2)ᶜ
  have hU_ne : U.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun h ↦ hne_univ (Set.compl_empty_iff.mp h))
  obtain ⟨xi, hxiU, hxi_uniq⟩ := claim2_cut_vertex hH.connected U hU_ne
  have hfin_C : Finite (G.deleteVerts {xi.1}).ConnectedComponent := by
    have : Finite V(G.deleteVerts {xi.1}) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset Graph.deleteVerts_le.vertexSet_mono)
    infer_instance
  let _ : Fintype (G.deleteVerts {xi.1}).ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent, Fintype E(compInduced G xi.1 C) :=
    fun C ↦
      have : Finite E(compInduced G xi.1 C) :=
        Set.Finite.to_subtype ((Set.toFinite E(G)).subset (compInduced_le G xi C).edgeSet_mono)
      Fintype.ofFinite E(compInduced G xi.1 C)
  have hD_no_consec : ¬ ∃ k, k ∈ feasibleOutDegrees G H xi ∧ k + 1 ∈ feasibleOutDegrees G H xi :=
    fun ⟨_, hk, hk1⟩ ↦ hno (observation_ob1_iii G hH xi hk hk1)
  let HC : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent, V(compInduced G xi.1 C) → Set ℕ :=
    fun C w ↦ H ⟨w.1, (compInduced_le G xi C).vertexSet_mono w.2⟩
  let xiC : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent, V(compInduced G xi.1 C) :=
    fun _ ↦ ⟨xi.1, Or.inl rfl⟩
  have hDC_step : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent,
      ∀ w : V(compInduced G xi.1 C), w ≠ xiC C →
        ∀ j : ℕ, j + 1 ≤ (compInduced G xi.1 C).degree w.1 → j ∉ HC C w → j + 1 ∈ HC C w := by
    intro C w hw j hj hnot
    have hw_ne : w.1 ≠ xi.1 := fun h ↦ hw (Subtype.ext h)
    have hwC : w.1 ∈ V(C.1) := w.2.resolve_left hw_ne
    rw [degree_compInduced_of_mem xi.1 C hwC] at hj
    exact hH.step_mem ⟨w.1, (compInduced_le G xi C).vertexSet_mono w.2⟩ j hj hnot
  have hDC_conn : ∀ C, (compInduced G xi.1 C).Connected :=
    fun C ↦ compInduced_connected hH.connected xi C
  have hDC_noncut : ∀ C, ¬ (compInduced G xi.1 C).IsCutVertex (xiC C).1 :=
    fun C ↦ not_isCutVertex_compInduced G xi.1 C
  have hDC_ne : ∀ C, (feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C)).Nonempty := by
    intro C
    have _ : (compInduced G xi.1 C).Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z hz.1⟩
    have _ : Finite V(compInduced G xi.1 C) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset (compInduced_le G xi C).vertexSet_mono)
    obtain ⟨oC, hoC⟩ := lemma_prop1_of_step _ (hDC_conn C) (HC C) (xiC C) (hDC_step C)
    exact ⟨oC.outdegree (xiC C), (mem_feasibleOutDegrees _).mpr ⟨oC, rfl, hoC⟩⟩
  have hDC_par : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent,
      feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C) =
        {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C.1)) | Odd k} ∨
      feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C) =
        {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C.1)) | Even k} := by
    intro C
    have _ : (compInduced G xi.1 C).Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z hz.1⟩
    have _ : Finite V(compInduced G xi.1 C) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset (compInduced_le G xi C).vertexSet_mono)
    have hpp :=
      lemma_prop_parity2_of_step _ (hDC_conn C) (HC C) (xiC C) (hDC_step C) (hDC_noncut C)
    rw [degree_compInduced_center xi.1 C] at hpp
    rcases hpp with ⟨k, hk, hk1⟩ | hodd | heven
    · exfalso
      choose g hg using fun C' ↦ hDC_ne C'
      let f0 := Function.update g C k
      let f1 := Function.update g C (k + 1)
      have hsum_eq : ∑ C', f1 C' = (∑ C', f0 C') + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ f1 (Finset.mem_univ C)
        have h0 := Finset.add_sum_erase Finset.univ f0 (Finset.mem_univ C)
        have her : ∑ C' ∈ Finset.univ.erase C, f1 C' = ∑ C' ∈ Finset.univ.erase C, f0 C' :=
          Finset.sum_congr rfl fun C' hC' ↦ by
            simp only [f1, f0, Function.update_of_ne (Finset.ne_of_mem_erase hC')]
        have hf1C : f1 C = k + 1 := Function.update_self C (k + 1) g
        have hf0C : f0 C = k := Function.update_self C k g
        rw [← h1, ← h0, her, hf1C, hf0C]
        omega
      have hf0_in : ∑ C', f0 C' ∈ feasibleOutDegrees G H xi := by
        rw [feasibleOutDegrees_eq_sum_compInduced G H xi]
        refine ⟨f0, fun C' ↦ ?_, rfl⟩
        by_cases hCC' : C' = C
        · subst hCC'; simpa [f0] using hk
        · simpa [f0, Function.update_of_ne hCC'] using hg C'
      have hf1_in : ∑ C', f1 C' ∈ feasibleOutDegrees G H xi := by
        rw [feasibleOutDegrees_eq_sum_compInduced G H xi]
        refine ⟨f1, fun C' ↦ ?_, rfl⟩
        by_cases hCC' : C' = C
        · subst hCC'; simpa [f1] using hk1
        · simpa [f1, Function.update_of_ne hCC'] using hg C'
      rw [hsum_eq] at hf1_in
      exact hD_no_consec ⟨∑ C', f0 C', hf0_in, hf1_in⟩
    · exact Or.inl hodd
    · exact Or.inr heven
  have hcov_par : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent,
      CompInUnion G V1 V2 xi.1 C →
      let aC := if ¬ ((compVerts G xi.1 C ∩ V1).ncard + edgeCountInduced G V(C.1) ≡
        incEdgeCount G xi.1 V(C.1) [MOD 2]) then 1 else 0
      let dC := incEdgeCount G xi.1 V(C.1)
      let bC := dC - (if ¬ ((compVerts G xi.1 C ∩ V1).ncard ≡
        edgeCountInduced G V(C.1) [MOD 2]) then 1 else 0)
      aC ≤ bC ∧ (bC - aC) % 2 = 0 ∧
        feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C) =
          {k ∈ Set.Icc aC bC | k % 2 = aC % 2} := by
    intro C hcomp aC dC bC
    have hd_pos : 0 < dC := incEdgeCount_pos_of_connected hH.connected xi C
    obtain ⟨k0, hk0⟩ := hDC_ne C
    rw [mem_feasibleOutDegrees _] at hk0
    obtain ⟨oC, hoC_deg, hoC_feas⟩ := hk0
    have hV_fin : Finite V(C.1) :=
      Set.Finite.to_subtype ((Set.toFinite V(G)).subset fun _ hv ↦
        Graph.deleteVerts_le.vertexSet_mono (C.property.le.vertexSet_mono hv))
    let _ : Fintype V(C.1) := Fintype.ofFinite V(C.1)
    have hC_sum := compInduced_sum_outdegree xi C oC
    have hC_closed : ∀ (i : ℕ) (hi : i < steps.length), steps[i].1 ∈ compVerts G xi.1 C →
        ∀ C' : (G.deleteVerts {steps[i].1.1}).ConnectedComponent,
          CompInUnion G (traceSets (V1Init G H) (V2Init G H) (steps.take i)).1
            (traceSets (V1Init G H) (V2Init G H) (steps.take i)).2 steps[i].1.1 C' →
          compVerts G steps[i].1.1 C' ⊆ compVerts G xi.1 C := by
      intro i hi hx_i_in C' hcomp' w hwC'
      have hx_not_prev : xi ∉ (traceSets (V1Init G H) (V2Init G H) (steps.take i)).1 ∪
          (traceSets (V1Init G H) (V2Init G H) (steps.take i)).2 := by
        intro hmem
        have hsub : (traceSets (V1Init G H) (V2Init G H) (steps.take i)).1 ∪
            (traceSets (V1Init G H) (V2Init G H) (steps.take i)).2 ⊆ V1 ∪ V2 := by
          rw [traceSets_union_eq, traceSets_union_eq]
          refine Set.union_subset_union_right _ fun z hz ↦ ?_
          simp only [Set.mem_ofPred_eq] at hz ⊢
          rw [List.map_take] at hz
          exact List.take_subset i _ hz
        exact hxiU (hsub hmem)
      have hx_not_C' : xi.1 ∉ V(C'.1) := fun hmem ↦
        hx_not_prev ((compInUnion_def _ _ _ _ _).mp hcomp' (mem_compVerts.mpr hmem))
      exact mem_compVerts.mpr (compVerts_subset_compVerts_of_notMem hH.connected
        (mem_compVerts.mp hx_i_in) hx_not_C' (mem_compVerts.mp hwC'))
    have hoC_D : ∀ v (hv : v ∈ compVerts G xi.1 C),
        oC.outdegree ⟨v.1, Or.inr (mem_compVerts.mp hv)⟩ ∈ H v := by
      intro v hv
      have hv_ne : (⟨v.1, Or.inr (mem_compVerts.mp hv)⟩ : V(compInduced G xi.1 C)) ≠ xiC C :=
        fun h ↦ by
          have hv' : v.1 ∈ V(C.1) := mem_compVerts.mp hv
          rw [Subtype.mk.inj h] at hv'
          exact notMem_vertexSet_component xi.1 C hv'
      exact hoC_feas ⟨v.1, Or.inr (mem_compVerts.mp hv)⟩ hv_ne
    have hD_links : ∀ y : V(G), y ∈ compVerts G xi.1 C →
        ∀ e z, G.IsLink e y.1 z → (compInduced G xi.1 C).IsLink e y.1 z :=
      fun _ hy _ _ hlink ↦ ⟨hlink, Or.inr (mem_compVerts.mp hy),
        mem_insert_of_mem_component_of_isLink xi.1 C (mem_compVerts.mp hy) hlink⟩
    have hcl1 := claim1_on_subgraph (compInduced G xi.1 C) (compInduced_le G xi C)
      (compVerts G xi.1 C) (fun _ hv ↦ Or.inr (mem_compVerts.mp hv)) hD_links oC hoC_D steps
      hg.1 hg.2.1 (isGoodStepPrefix_step_parity hno hg) hC_closed steps.length le_rfl
    rw [List.take_length] at hcl1
    have hpar_V : (∑ v : V(C.1), oC.outdegree ⟨v.1, Or.inr v.2⟩) ≡
        (compVerts G xi.1 C ∩ V1).ncard [MOD 2] := by
      have hC'V : V(C.1) ⊆ V(G) := fun _ hv ↦
        Graph.deleteVerts_le.vertexSet_mono (C.property.le.vertexSet_mono hv)
      have hcard_inter : (compVerts G xi.1 C ∩ V1).ncard =
          ∑ v : V(C.1), if (⟨v.1, hC'V v.2⟩ : V(G)) ∈ V1 then 1 else 0 := by
        have hfilt : ((Finset.univ.filter fun v : V(C.1) ↦
            (⟨v.1, hC'V v.2⟩ : V(G)) ∈ V1 : Finset V(C.1)) : Set V(C.1)) =
            (fun v : V(C.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) ⁻¹' (compVerts G xi.1 C ∩ V1) := by
          ext v; simp [mem_compVerts, v.2]
        have hinj : Function.Injective (fun v : V(C.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) :=
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        have himg : (fun v : V(C.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) ''
            ((fun v : V(C.1) ↦ (⟨v.1, hC'V v.2⟩ : V(G))) ⁻¹' (compVerts G xi.1 C ∩ V1)) =
            compVerts G xi.1 C ∩ V1 := by
          ext w
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, mem_compVerts]
          exact ⟨fun ⟨v, ⟨_, hw1⟩, hvw⟩ ↦ ⟨hvw ▸ v.2, hvw ▸ hw1⟩, fun ⟨hwC, hw1⟩ ↦
            ⟨⟨w.1, hwC⟩, ⟨hwC, hw1⟩, Subtype.ext rfl⟩⟩
        have hnc : (Finset.univ.filter fun v : V(C.1) ↦
            (⟨v.1, hC'V v.2⟩ : V(G)) ∈ V1).card = (compVerts G xi.1 C ∩ V1).ncard := by
          rw [← Set.ncard_coe_finset, hfilt, ← Set.ncard_image_of_injective _ hinj, himg]
        rw [← hnc, Finset.card_filter]
      rw [Nat.ModEq, hcard_inter, Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      let vG : V(G) := ⟨v.1, hC'V v.2⟩
      by_cases hv1 : vG ∈ V1
      · have hv1' : (⟨v.1, hC'V v.2⟩ : V(G)) ∈ V1 := hv1
        simp only [hv1', ↓reduceIte]
        rw [Nat.odd_iff.mp (hcl1.1 vG (mem_compVerts.mpr v.2) hv1)]
      · have hv2 : vG ∈ V2 :=
          ((compInUnion_def _ _ _ _ _).mp hcomp (mem_compVerts.mpr v.2)).resolve_left hv1
        have hv1' : (⟨v.1, hC'V v.2⟩ : V(G)) ∉ V1 := hv1
        simp only [hv1', ↓reduceIte]
        rw [Nat.even_iff.mp (hcl1.2 vG (mem_compVerts.mpr v.2) hv2)]
    have hk0_mod : k0 % 2 = aC % 2 := by
      rw [Nat.ModEq] at hpar_V
      dsimp only [aC, dC, xiC] at *
      have h2 := congrArg (· % 2) hC_sum
      rw [hoC_deg] at h2
      split_ifs <;> simp only [Nat.ModEq] at * <;> omega
    have hb_mod : bC % 2 = aC % 2 ∧ aC ≤ bC := by
      rw [Nat.ModEq] at hpar_V
      dsimp only [aC, bC, dC, xiC] at *
      have h2 := congrArg (· % 2) hC_sum
      rw [hoC_deg] at h2
      split_ifs <;> simp only [Nat.ModEq] at * <;> omega
    refine ⟨hb_mod.2, by omega, ?_⟩
    rcases hDC_par C with hodd | heven
    · have hk0_in : k0 ∈ {k ∈ Set.Icc 0 dC | Odd k} := by
        rw [← hodd]; exact (mem_feasibleOutDegrees _).mpr ⟨oC, hoC_deg, hoC_feas⟩
      have ha1 : aC % 2 = 1 := by
        have := hk0_in.2
        rw [Nat.odd_iff] at this
        omega
      rw [hodd]
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.odd_iff]
      have ha_le1 : aC ≤ 1 := by dsimp only [aC]; split_ifs <;> omega
      have hb_le_d : bC ≤ dC := Nat.sub_le _ _
      have hd_sub_b : dC - bC ≤ 1 := by dsimp only [bC]; split_ifs <;> omega
      exact ⟨fun ⟨hmd, hm1⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩,
        fun ⟨⟨_, hmb⟩, hm⟩ ↦ ⟨hmb.trans hb_le_d, hm.trans ha1⟩⟩
    · have hk0_in : k0 ∈ {k ∈ Set.Icc 0 dC | Even k} := by
        rw [← heven]; exact (mem_feasibleOutDegrees _).mpr ⟨oC, hoC_deg, hoC_feas⟩
      have ha0 : aC % 2 = 0 := by
        have := hk0_in.2
        rw [Nat.even_iff] at this
        omega
      rw [heven]
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.even_iff]
      have ha_le1 : aC ≤ 1 := by dsimp only [aC]; split_ifs <;> omega
      have hb_le_d : bC ≤ dC := Nat.sub_le _ _
      have hd_sub_b : dC - bC ≤ 1 := by dsimp only [bC]; split_ifs <;> omega
      exact ⟨fun ⟨hmd, hm0⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩,
        fun ⟨⟨_, hmb⟩, hm⟩ ↦ ⟨hmb.trans hb_le_d, hm.trans ha0⟩⟩
  have hnoncov : ∀ C₁ C₂ : (G.deleteVerts {xi.1}).ConnectedComponent,
      ¬ CompInUnion G V1 V2 xi.1 C₁ → ¬ CompInUnion G V1 V2 xi.1 C₂ → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    rw [compInUnion_def, Set.not_subset] at h1 h2
    obtain ⟨w₁, hw₁C, hw₁U⟩ := h1
    obtain ⟨w₂, hw₂C, hw₂U⟩ := h2
    exact hxi_uniq C₁ C₂ ⟨w₁, hw₁C, hw₁U⟩ ⟨w₂, hw₂C, hw₂U⟩
  let a : (G.deleteVerts {xi.1}).ConnectedComponent → ℕ := fun C ↦
    if CompInUnion G V1 V2 xi.1 C then
      (if ¬ ((compVerts G xi.1 C ∩ V1).ncard + edgeCountInduced G V(C.1) ≡
        incEdgeCount G xi.1 V(C.1) [MOD 2]) then 1 else 0)
    else if feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C) =
        {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C.1)) | Odd k} then 1 else 0
  let drop_c : (G.deleteVerts {xi.1}).ConnectedComponent → ℕ := fun C ↦
    if CompInUnion G V1 V2 xi.1 C then
      (if ¬ ((compVerts G xi.1 C ∩ V1).ncard ≡ edgeCountInduced G V(C.1) [MOD 2]) then 1 else 0)
    else
      let dC := incEdgeCount G xi.1 V(C.1)
      if feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C) =
          {k ∈ Set.Icc 0 dC | Odd k} then (if dC % 2 = 1 then 0 else 1)
      else (if dC % 2 = 0 then 0 else 1)
  let b_up : (G.deleteVerts {xi.1}).ConnectedComponent → ℕ := fun C ↦
    incEdgeCount G xi.1 V(C.1) - drop_c C
  have hC_all : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent,
      a C ≤ b_up C ∧ (b_up C - a C) % 2 = 0 ∧
      feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C) =
        {k ∈ Set.Icc (a C) (b_up C) | k % 2 = a C % 2} := by
    intro C
    by_cases hcomp : CompInUnion G V1 V2 xi.1 C
    · simpa only [a, b_up, drop_c, hcomp, ↓reduceIte] using hcov_par C hcomp
    · have hd_pos : 0 < incEdgeCount G xi.1 V(C.1) :=
        incEdgeCount_pos_of_connected hH.connected xi C
      rcases hDC_par C with hodd | heven
      · simp only [a, b_up, drop_c, hcomp, ↓reduceIte, hodd]
        split_ifs with hd_par
        · refine ⟨hd_pos, by omega, ?_⟩
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.odd_iff]
          exact ⟨fun ⟨hk, hk1⟩ ↦ ⟨⟨by omega, hk⟩, hk1⟩, fun ⟨⟨_, hk⟩, hk1⟩ ↦ ⟨hk, hk1⟩⟩
        · refine ⟨by omega, by omega, ?_⟩
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.odd_iff]
          exact ⟨fun ⟨hk, hk1⟩ ↦ ⟨⟨by omega, by omega⟩, hk1⟩, fun ⟨⟨_, hk⟩, hk1⟩ ↦ ⟨by omega, hk1⟩⟩
      · have hnot_odd : {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C.1)) | Even k} ≠
            {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C.1)) | Odd k} := by
          intro heq
          have h0 : 0 ∈ {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C.1)) | Even k} :=
            ⟨⟨le_rfl, Nat.zero_le _⟩, Even.zero⟩
          rw [heq] at h0
          exact Nat.not_odd_zero h0.2
        simp only [a, b_up, drop_c, hcomp, ↓reduceIte, heven, hnot_odd]
        split_ifs with hd_par
        · refine ⟨Nat.zero_le _, by omega, ?_⟩
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.even_iff]
          exact ⟨fun ⟨hk, hk0⟩ ↦ ⟨hk, hk0⟩, fun ⟨hk, hk0⟩ ↦ ⟨hk, hk0⟩⟩
        · refine ⟨Nat.zero_le _, by omega, ?_⟩
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, Nat.even_iff]
          exact ⟨fun ⟨hk, hk0⟩ ↦ ⟨by omega, hk0⟩, fun ⟨hk, hk0⟩ ↦ ⟨by omega, hk0⟩⟩
  have hmink := minkowskiSum_stepTwo Finset.univ a b_up
    (fun C ↦ feasibleOutDegrees (compInduced G xi.1 C) (HC C) (xiC C))
    (fun C _ ↦ (hC_all C).1) (fun C _ ↦ (hC_all C).2.1) (fun C _ ↦ (hC_all C).2.2)
  have hD_eq_mink : feasibleOutDegrees G H xi =
      {k ∈ Set.Icc (∑ C, a C) (∑ C, b_up C) | k % 2 = (∑ C, a C) % 2} := by
    rw [feasibleOutDegrees_eq_sum_compInduced G H xi]
    simpa only [Finset.mem_univ, forall_true_left] using hmink
  let l := lowerCount G V1 V2 xi
  let t := upperDrop G V1 V2 xi
  let u := upperBound G V1 V2 xi
  have hl_sum : l = ∑ C : (G.deleteVerts {xi.1}).ConnectedComponent,
      if CompInUnion G V1 V2 xi.1 C ∧
          ¬ ((compVerts G xi.1 C ∩ V1).ncard + edgeCountInduced G V(C.1) ≡
            incEdgeCount G xi.1 V(C.1) [MOD 2]) then 1 else 0 := by
    dsimp only [l]
    rw [lowerCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have ht_sum : t = ∑ C : (G.deleteVerts {xi.1}).ConnectedComponent,
      if CompInUnion G V1 V2 xi.1 C ∧
          ¬ ((compVerts G xi.1 C ∩ V1).ncard ≡ edgeCountInduced G V(C.1) [MOD 2])
          then 1 else 0 := by
    dsimp only [t]
    rw [upperDrop_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have ha_diff : ∃ a_exc ≤ 1, ∑ C, a C = l + a_exc := by
    by_cases hex : ∃ C₀ : (G.deleteVerts {xi.1}).ConnectedComponent, ¬ CompInUnion G V1 V2 xi.1 C₀
    · obtain ⟨C₀, hC₀⟩ := hex
      have huniq : ∀ C, ¬ CompInUnion G V1 V2 xi.1 C → C = C₀ := fun C hC ↦ hnoncov C C₀ hC hC₀
      let a₀ := if feasibleOutDegrees (compInduced G xi.1 C₀) (HC C₀) (xiC C₀) =
          {k ∈ Set.Icc 0 (incEdgeCount G xi.1 V(C₀.1)) | Odd k} then 1 else 0
      refine ⟨a₀, by dsimp only [a₀]; split_ifs <;> omega, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ C₀), hl_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₀)]
      have h0 : (if CompInUnion G V1 V2 xi.1 C₀ ∧
          ¬ ((compVerts G xi.1 C₀ ∩ V1).ncard + edgeCountInduced G V(C₀.1) ≡
            incEdgeCount G xi.1 V(C₀.1) [MOD 2]) then 1 else 0) = 0 := by
        simp [hC₀]
      have haC₀ : a C₀ = a₀ := by simp [a, a₀, hC₀]
      have her : ∑ C ∈ Finset.univ.erase C₀, a C = ∑ C ∈ Finset.univ.erase C₀,
          if CompInUnion G V1 V2 xi.1 C ∧
            ¬ ((compVerts G xi.1 C ∩ V1).ncard + edgeCountInduced G V(C.1) ≡
              incEdgeCount G xi.1 V(C.1) [MOD 2]) then 1 else 0 := by
        refine Finset.sum_congr rfl fun C hC ↦ ?_
        have hcompC : CompInUnion G V1 V2 xi.1 C := by
          by_contra hnot
          exact (Finset.ne_of_mem_erase hC) (huniq C hnot)
        simp [a, hcompC]
      rw [h0, Nat.zero_add, haC₀, her, Nat.add_comm]
    · push Not at hex
      refine ⟨0, Nat.zero_le 1, ?_⟩
      rw [Nat.add_zero, hl_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      simp [a, hex C]
  have hb_diff : ∃ d_exc ≤ 1, d_exc ≤ u ∧ ∑ C, b_up C = u - d_exc := by
    have hdeg_sum := degree_eq_sum_incEdgeCount xi
    have hd_sub_le : ∀ C : (G.deleteVerts {xi.1}).ConnectedComponent,
        drop_c C ≤ incEdgeCount G xi.1 V(C.1) := by
      intro C
      have hd_pos := incEdgeCount_pos_of_connected hH.connected xi C
      dsimp only [drop_c]
      split_ifs <;> omega
    have hsum_b : ∑ C, b_up C = G.degree xi.1 - ∑ C, drop_c C := by
      change ∑ C, (incEdgeCount G xi.1 V(C.1) - drop_c C) = _
      rw [Finset.sum_tsub_distrib Finset.univ (fun C _ ↦ hd_sub_le C), ← hdeg_sum]
    have hdrop_split : ∃ d_exc ≤ 1, ∑ C, drop_c C = t + d_exc := by
      by_cases hex : ∃ C₀ : (G.deleteVerts {xi.1}).ConnectedComponent, ¬ CompInUnion G V1 V2 xi.1 C₀
      · obtain ⟨C₀, hC₀⟩ := hex
        have huniq : ∀ C, ¬ CompInUnion G V1 V2 xi.1 C → C = C₀ := fun C hC ↦ hnoncov C C₀ hC hC₀
        refine ⟨drop_c C₀, by dsimp only [drop_c]; split_ifs <;> omega, ?_⟩
        rw [← Finset.add_sum_erase Finset.univ drop_c (Finset.mem_univ C₀), ht_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C₀)]
        have h0 : (if CompInUnion G V1 V2 xi.1 C₀ ∧
            ¬ ((compVerts G xi.1 C₀ ∩ V1).ncard ≡ edgeCountInduced G V(C₀.1) [MOD 2])
            then 1 else 0) = 0 := by
          simp [hC₀]
        have her : ∑ C ∈ Finset.univ.erase C₀, drop_c C = ∑ C ∈ Finset.univ.erase C₀,
            if CompInUnion G V1 V2 xi.1 C ∧
              ¬ ((compVerts G xi.1 C ∩ V1).ncard ≡ edgeCountInduced G V(C.1) [MOD 2])
              then 1 else 0 := by
          refine Finset.sum_congr rfl fun C hC ↦ ?_
          have hcompC : CompInUnion G V1 V2 xi.1 C := by
            by_contra hnot
            exact (Finset.ne_of_mem_erase hC) (huniq C hnot)
          simp [drop_c, hcompC]
        rw [h0, Nat.zero_add, her, Nat.add_comm]
      · push Not at hex
        refine ⟨0, Nat.zero_le 1, ?_⟩
        rw [Nat.add_zero, ht_sum]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        simp [drop_c, hex C]
    obtain ⟨d_exc, hd_exc1, hdrop_eq⟩ := hdrop_split
    have hsum_le_deg : ∑ C, drop_c C ≤ G.degree xi.1 := by
      rw [hdeg_sum]
      exact Finset.sum_le_sum fun C _ ↦ hd_sub_le C
    have hu_eq : u = G.degree xi.1 - t := upperBound_def G V1 V2 xi
    refine ⟨d_exc, hd_exc1, by omega, ?_⟩
    rw [hsum_b, hdrop_eq, hu_eq]
    omega
  obtain ⟨a_exc, ha_exc1, ha_eq⟩ := ha_diff
  obtain ⟨d_exc, hd_exc1, hd_exc_u, hb_eq⟩ := hb_diff
  have hab_sum_le : ∑ C, a C ≤ ∑ C, b_up C := Finset.sum_le_sum fun C _ ↦ (hC_all C).1
  have hab_sum_par : (∑ C, b_up C - ∑ C, a C) % 2 = 0 := by
    have hsum_sub : ∑ C, b_up C - ∑ C, a C = ∑ C, (b_up C - a C) :=
      (Finset.sum_tsub_distrib Finset.univ fun C _ ↦ (hC_all C).1).symm
    rw [hsum_sub, Finset.sum_nat_mod]
    have hz : ∑ C : (G.deleteVerts {xi.1}).ConnectedComponent, (b_up C - a C) % 2 = 0 := by
      refine Finset.sum_eq_zero fun C _ ↦ (hC_all C).2.1
    simp [hz]
  let b_choice : Bool := decide ((∑ C, a C) % 2 = 0)
  have hb_eq_par : (∑ C, a C) % 2 = if b_choice then 0 else 1 := by
    dsimp only [b_choice]
    by_cases h0 : (∑ C, a C) % 2 = 0
    · simp [h0]
    · have hlt : (∑ C, a C) % 2 < 2 := Nat.mod_lt _ (by omega)
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  have hD_fin : feasibleOutDegrees G H xi =
      {m ∈ Set.Icc l u | if b_choice then Even m else Odd m} := by
    rw [hD_eq_mink]
    ext m
    have hmod_b : (u - d_exc) % 2 = (l + a_exc) % 2 := by
      rw [← ha_eq, ← hb_eq]
      omega
    have hpar_iff : m % 2 = (∑ C, a C) % 2 ↔ (if b_choice then Even m else Odd m) := by
      rw [hb_eq_par]
      cases b_choice
      · simp [Nat.odd_iff]
      · simp [Nat.even_iff]
    have hmod_step : m % 2 = (∑ C, a C) % 2 →
        (∑ C, a C ≤ m ∧ m ≤ ∑ C, b_up C ↔ l ≤ m ∧ m ≤ u) := by
      intro hm
      rw [ha_eq] at hm
      rw [ha_eq, hb_eq]
      omega
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hlu, hm⟩ ↦ ⟨(hmod_step hm).mp hlu, hpar_iff.mp hm⟩,
      fun ⟨hlu, hm⟩ ↦ have hm' := hpar_iff.mpr hm; ⟨(hmod_step hm').mpr hlu, hm'⟩⟩
  refine ⟨xi, b_choice, hxiU, ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hg.1, List.nodup_singleton _, fun v hv w hw hvw ↦ ?_⟩
    rw [List.mem_singleton] at hw
    dsimp only at hw
    have hv_eq : v = xi := hvw.trans hw
    subst hv_eq
    exact hxiU (traceSets_union_eq (V1Init G H) (V2Init G H) steps ▸
      Set.mem_union_right _ (by simpa only [Set.mem_ofPred_eq] using hv))
  · intro v hv
    rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv_old | rfl
    · exact hg.2.1 v hv_old
    · exact fun hmem ↦ hxiU (traceSets_union_eq (V1Init G H) (V2Init G H) steps ▸
        Set.mem_union_left _ hmem)
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < steps.length
    · have htake : (steps ++ [(xi, b_choice)]).take i = steps.take i :=
        List.take_append_of_le_length (Nat.le_of_lt hlt)
      have hget : (steps ++ [(xi, b_choice)])[i] = steps[i] :=
        List.getElem_append_left hlt
      dsimp only
      rw [htake, hget]
      exact hg.2.2 i hlt
    · have hieq : i = steps.length := by omega
      subst hieq
      have htake : (steps ++ [(xi, b_choice)]).take steps.length = steps := by
        simp [List.take_left']
      have hget : (steps ++ [(xi, b_choice)])[steps.length] = (xi, b_choice) := by
        simp
      dsimp only
      rw [htake, hget]
      exact hD_fin

/-- **Theorem `\label{main}`**: Let `(G, H)` be a dense pair on a finite loopless multigraph. Then
`G` admits an `H`-orientation iff there exists no parity trace with `|V^1| ≢ e(G) [MOD 2]`. -/
theorem theorem_main (G : Graph α β) [G.Loopless] [Fintype E(G)] [Finite V(G)]
    {H : V(G) → Set ℕ} (hH : IsDense G H) :
    HasHOrientation G H ↔
      ¬ ∃ T : ParityTrace G H, ¬ (T.V1.ncard ≡ E(G).ncard [MOD 2]) := by
  constructor
  · rintro ho_ex ⟨T, hne⟩
    rw [hasHOrientation_def] at ho_ex
    obtain ⟨o, ho⟩ := ho_ex
    have hcl1 := claim1_parity G o ho T T.steps.length le_rfl
    rw [List.take_length] at hcl1
    have hpar : ∀ x : V(G), Odd (o.outdegree x) ↔ x ∈ T.V1 := by
      intro x
      constructor
      · intro hodd
        by_contra hx1
        have hx2 : x ∈ T.V2 := by
          have huniv := T.V1_union_V2
          have hmem : x ∈ T.V1 ∪ T.V2 := huniv ▸ Set.mem_univ x
          exact hmem.resolve_left hx1
        rw [ParityTrace.V2_def] at hx2
        exact (Nat.not_even_iff_odd.mpr hodd) (hcl1.2 x hx2)
      · intro hx1
        rw [ParityTrace.V1_def] at hx1
        exact hcl1.1 x hx1
    exact hne (modEq_two_ncard_of_forall_outdegree_parity G o T.V1 hpar)
  · intro hno_bad
    by_contra hno
    classical
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have hbuild : ∀ (n : ℕ) (steps : List (V(G) × Bool)),
        IsGoodStepPrefix G H steps →
        (Finset.univ.filter fun v : V(G) ↦
          v ∉ (traceSets (V1Init G H) (V2Init G H) steps).1 ∪
            (traceSets (V1Init G H) (V2Init G H) steps).2).card = n →
        ∃ steps_full : List (V(G) × Bool),
          IsGoodStepPrefix G H steps_full ∧
          (traceSets (V1Init G H) (V2Init G H) steps_full).1 ∪
            (traceSets (V1Init G H) (V2Init G H) steps_full).2 = Set.univ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro steps hg hcard
        by_cases huniv : (traceSets (V1Init G H) (V2Init G H) steps).1 ∪
            (traceSets (V1Init G H) (V2Init G H) steps).2 = Set.univ
        · exact ⟨steps, hg, huniv⟩
        · obtain ⟨x, b, hx_not, hg'⟩ := extend_good_prefix hH hno steps hg huniv
          let U₀ := Finset.univ.filter fun v : V(G) ↦
            v ∉ (traceSets (V1Init G H) (V2Init G H) steps).1 ∪
              (traceSets (V1Init G H) (V2Init G H) steps).2
          let U₁ := Finset.univ.filter fun v : V(G) ↦
            v ∉ (traceSets (V1Init G H) (V2Init G H) (steps ++ [(x, b)])).1 ∪
              (traceSets (V1Init G H) (V2Init G H) (steps ++ [(x, b)])).2
          have hsub : U₁ ⊆ U₀ := by
            intro v hv
            simp only [U₁, U₀, Finset.mem_filter, Finset.mem_univ, true_and,
              traceSets_union_eq] at hv ⊢
            intro hmem
            apply hv
            rcases hmem with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (by simp only [Set.mem_ofPred_eq, List.map_append, List.map_singleton,
                List.mem_append, List.mem_singleton] at h2 ⊢; exact Or.inl h2)
          have hx_in0 : x ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_not⟩
          have hx_not1 : x ∉ U₁ := by
            simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and, traceSets_union_eq,
              not_not]
            exact Or.inr (by simp)
          have hlt : U₁.card < U₀.card :=
            Finset.card_lt_card ⟨hsub, fun hsup ↦ hx_not1 (hsup hx_in0)⟩
          rw [hcard] at hlt
          exact ih U₁.card hlt (steps ++ [(x, b)]) hg' rfl
    have hg0 : IsGoodStepPrefix G H [] :=
      ⟨List.nodup_nil, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ hi ↦ by simp at hi⟩
    obtain ⟨steps_full, hg_full, huniv_full⟩ := hbuild _ [] hg0 rfl
    have hcov : ∀ v : V(G), v ∈ steps_full.map Prod.fst ↔ v ∉ V1Init G H ∪ V2Init G H := by
      intro v
      refine ⟨hg_full.2.1 v, fun hnot ↦ ?_⟩
      have hmem : v ∈ (traceSets (V1Init G H) (V2Init G H) steps_full).1 ∪
          (traceSets (V1Init G H) (V2Init G H) steps_full).2 := huniv_full ▸ Set.mem_univ v
      rw [traceSets_union_eq] at hmem
      exact hmem.resolve_left hnot
    let T : ParityTrace G H :=
      ⟨steps_full, hg_full.1, hcov, isGoodStepPrefix_step_parity hno hg_full⟩
    apply hno_bad
    refine ⟨T, ?_⟩
    cases hst : T.steps using List.reverseRecOn with
    | nil =>
      have hfix : ∀ x : V(G), HasFixedParity (H x) := by
        intro x
        have hx_not : x ∉ T.steps.map Prod.fst := by simp [hst]
        have hx_mem : x ∈ V1Init G H ∪ V2Init G H := by
          by_contra hnot
          exact hx_not ((T.covers_unfixed x).mpr hnot)
        exact mem_V1Init_union_V2Init_iff.mp hx_mem
      have hV1_eq : T.V1 = V1Init G H := by
        simp [ParityTrace.V1_def, hst]
      rw [hV1_eq]
      exact not_modEq_two_V1Init_of_forall_hasFixedParity G hH hno hfix
    | append_singleton init xb =>
      obtain ⟨xk, bk⟩ := xb
      obtain ⟨o, ho_feas⟩ := lemma_prop1 G hH xk
      have hlen_lt : init.length < T.steps.length := by simp [hst]
      have hxk_not_init : xk ∉ init.map Prod.fst := by
        have hnd := T.nodup_vertices
        rw [hst, List.map_append, List.map_singleton, List.nodup_append] at hnd
        exact fun hmem ↦ hnd.2.2 xk hmem xk (by simp) rfl
      have hxk_not_init0 : xk ∉ V1Init G H ∪ V2Init G H := by
        have := (T.covers_unfixed xk).mp
        rw [hst] at this
        exact this (by simp)
      have hD_closed : ∀ (i : ℕ) (hi : i < init.length), init[i].1 ∈ ({xk} : Set V(G))ᶜ →
          let prev := traceSets (V1Init G H) (V2Init G H) (init.take i)
          ∀ C' : (G.deleteVerts {init[i].1.1}).ConnectedComponent,
            CompInUnion G prev.1 prev.2 init[i].1.1 C' →
            compVerts G init[i].1.1 C' ⊆ ({xk} : Set V(G))ᶜ := by
        intro i hi _ prev C' hcomp w hwC' hwx
        have hwx' : w = xk := hwx
        have hmem : w ∈ prev.1 ∪ prev.2 :=
          (compInUnion_def _ _ _ _ _).mp hcomp hwC'
        rw [traceSets_union_eq] at hmem
        rcases hmem with h1 | h2
        · exact hxk_not_init0 (hwx' ▸ h1)
        · rw [Set.mem_ofPred_eq, List.map_take] at h2
          exact hxk_not_init (List.take_subset i _ (hwx' ▸ h2))
      have hinit_nodup : (init.map Prod.fst).Nodup := by
        have hnd := T.nodup_vertices
        rw [hst, List.map_append, List.nodup_append] at hnd
        exact hnd.1
      have hinit_fres : ∀ v ∈ init.map Prod.fst, v ∉ V1Init G H ∪ V2Init G H := by
        intro v hv
        exact (T.covers_unfixed v).mp (by rw [hst]; simp [hv])
      have hinit_step : ∀ (i : ℕ) (hi : i < init.length),
          let prev := traceSets (V1Init G H) (V2Init G H) (init.take i)
          let l := lowerCount G prev.1 prev.2 init[i].1
          let u := upperBound G prev.1 prev.2 init[i].1
          ∀ m ∈ Set.Icc l u ∩ H init[i].1, if init[i].2 then Odd m else Even m := by
        intro i hi
        have hiT : i < T.steps.length := by rw [hst]; simp; omega
        have hi_app : i < (init ++ [(xk, bk)]).length := by simp; omega
        have hst_take : T.steps.take i = init.take i := by
          rw [hst, List.take_append_of_le_length (Nat.le_of_lt hi)]
        have hst_get : T.steps[i] = init[i] := by
          have : (init ++ [(xk, bk)])[i]'hi_app = init[i] := List.getElem_append_left hi
          simpa [hst] using this
        have hpar := T.step_parity i hiT
        dsimp only at hpar ⊢
        rwa [hst_take, hst_get] at hpar
      have ho_D : ∀ v (hv : v ∈ ({xk} : Set V(G))ᶜ), o.outdegree v ∈ H v :=
        fun v hv ↦ ho_feas v hv
      have hcl1 := claim1_on_subgraph G le_rfl ({xk}ᶜ) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ h)
        o ho_D init hinit_nodup hinit_fres hinit_step hD_closed init.length le_rfl
      rw [List.take_length] at hcl1
      let prev_k := traceSets (V1Init G H) (V2Init G H) init
      have hV1_union_prev : prev_k.1 ∪ prev_k.2 = ({xk} : Set V(G))ᶜ := by
        ext v
        simp only [prev_k, traceSets_union_eq, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro (h0 | hi) rfl
          · exact hxk_not_init0 h0
          · exact hxk_not_init hi
        · intro hvne
          have hmem : v ∈ V1Init G H ∪ V2Init G H ∨ v ∈ T.steps.map Prod.fst := by
            by_cases h0 : v ∈ V1Init G H ∪ V2Init G H
            · exact Or.inl h0
            · exact Or.inr ((T.covers_unfixed v).mpr h0)
          rcases hmem with h0 | hT
          · exact Or.inl h0
          · rw [hst, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hT
            exact Or.inr (hT.resolve_right hvne)
      have hpar : ∀ x : V(G), x ≠ xk → (Odd (o.outdegree x) ↔ x ∈ T.V1) := by
        intro x hne
        have hx_prev : x ∈ prev_k.1 ∪ prev_k.2 := hV1_union_prev ▸ hne
        have hV1_eq : x ∈ T.V1 ↔ x ∈ prev_k.1 := by
          rw [ParityTrace.V1_def, hst, traceSets_concat]
          cases bk <;> simp [prev_k, hne]
        rw [hV1_eq]
        rcases hx_prev with hx1 | hx2
        · exact iff_of_true (hcl1.1 x hne hx1) hx1
        · have hx_not1 : x ∉ prev_k.1 := by
            have hdisj := traceSets_disjoint (V1Init G H) (V2Init G H) init
              (disjoint_V1Init_V2Init G H) hinit_nodup hinit_fres
            exact Set.disjoint_right.mp hdisj hx2
          exact iff_of_false (Nat.not_odd_iff_even.mpr (hcl1.2 x hne hx2)) hx_not1
      have hmis : ¬ (Odd (o.outdegree xk) ↔ xk ∈ T.V1) := by
        have hget : T.steps[init.length] = (xk, bk) := by
          simp [hst]
        have hD_k := hg_full.2.2 init.length hlen_lt
        dsimp only [T] at hget hD_k
        change feasibleOutDegrees G H steps_full[init.length].1 = _ at hD_k
        have hget' : steps_full[init.length] = (xk, bk) := hget
        rw [hget'] at hD_k
        have ho_in : o.outdegree xk ∈ feasibleOutDegrees G H xk :=
          (mem_feasibleOutDegrees G).mpr ⟨o, rfl, ho_feas⟩
        rw [hD_k] at ho_in
        simp only [Set.mem_ofPred_eq] at ho_in
        have hxk_not_V1init : xk ∉ prev_k.1 := by
          intro hmem
          have hmem' : xk ∈ prev_k.1 ∪ prev_k.2 := Or.inl hmem
          rw [hV1_union_prev] at hmem'
          exact hmem' rfl
        rw [ParityTrace.V1_def, hst, traceSets_concat]
        cases hbk : bk
        · simp only [hbk, Bool.false_eq_true, ↓reduceIte] at ho_in ⊢
          exact fun heq ↦ hxk_not_V1init (heq.mp ho_in.2)
        · simp only [hbk, ↓reduceIte] at ho_in ⊢
          exact fun heq ↦ (Nat.not_even_iff_odd.mpr (heq.mpr (Set.mem_insert _ _))) ho_in.2
      exact not_modEq_two_ncard_of_mismatch_at G o T.V1 xk hpar hmis

end MainTheoremSection

end Papers.arxiv_2310_15650
