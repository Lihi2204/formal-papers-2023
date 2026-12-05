module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2301_01696.TreeCaseForkObs
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI
import Papers.arxiv_2301_01696.TreeCaseForkCoreAux

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (`TreeCaseForkCore`): Core Spec, 2-Block Bound, and Finder Correctness

This module establishes `forkCoreSpec_and_blocks` (`obs:iso_forks`, `def:tau_caseF`),
`findCaseFork_sound`, and `findCaseFork_complete`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section ForkWitnessSpec

private theorem forkCore_Q_pre_aux {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hsrc_mem_i : ∀ idx < 2 * (2 * k * (2 * k)), sources.getD idx 0 ∈ T.vertices)
    (hrA_props : ∀ idx < 2 * (2 * k * (2 * k)),
      ∃ w, w ∈ T.vertices ∧ rayEndLen T (sources.getD idx 0) w = some (raysA.getD idx []) ∧
        (raysA.getD idx []).length = a + 1)
    (hrB_props : ∀ idx < 2 * (2 * k * (2 * k)),
      ∃ w, w ∈ T.vertices ∧ rayEndLen T (sources.getD idx 0) w = some (raysB.getD idx []) ∧
        (raysB.getD idx []).length = b + 1 ∧ raysB.getD idx [] ≠ raysA.getD idx [])
    (hrA_0 : ∀ idx < 2 * (2 * k * (2 * k)),
      (raysA.getD idx []).getD 0 0 = sources.getD idx 0)
    (hrB_0 : ∀ idx < 2 * (2 * k * (2 * k)),
      (raysB.getD idx []).getD 0 0 = sources.getD idx 0)
    (hcv_s1 : ∀ v < 2 * k * (2 * k),
      coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD (2 * v) 0) = forkV1 v)
    (hcv_s2 : ∀ v < 2 * k * (2 * k),
      coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD (2 * v + 1) 0) = forkV2 v)
    (hcv_rA1 : ∀ v < 2 * k * (2 * k), ∀ t < a,
      coreVal (forkCoreMap k a b sources raysA raysB) ((raysA.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v)
    (hcv_rB1 : ∀ v < 2 * k * (2 * k), ∀ t < b,
      coreVal (forkCoreMap k a b sources raysA raysB) ((raysB.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v)
    (hcv_rA2 : ∀ v < 2 * k * (2 * k), ∀ t < a,
      coreVal (forkCoreMap k a b sources raysA raysB)
        ((raysA.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v)
    (hcv_rB2 : ∀ v < 2 * k * (2 * k), ∀ t < b,
      coreVal (forkCoreMap k a b sources raysA raysB)
        ((raysB.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v) :
    ∀ (q₁ q₂ : ℕ), (forkQ k a b).toSimpleGraph.Adj q₁ q₂ →
      ∃ x y, x ∈ coreVerts (forkCoreMap k a b sources raysA raysB) ∧
        y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) ∧
        T.toSimpleGraph.Adj x y ∧
        coreVal (forkCoreMap k a b sources raysA raysB) x = q₁ ∧
        coreVal (forkCoreMap k a b sources raysA raysB) y = q₂ := by
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  let Q := forkQ k a b
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := le_trans ha hab
  have hdir : ∀ (q₁ q₂ : ℕ), (q₁, q₂) ∈ Q.edges →
      ∃ x y, x ∈ C ∧ y ∈ C ∧ T.toSimpleGraph.Adj x y ∧
        coreVal coreMap x = q₁ ∧ coreVal coreMap y = q₂ := by
    intro q₁ q₂ he
    obtain ⟨v, hv, hS | hM | hB | hL⟩ := forkQ_mem_edges_iff.mp he
    · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v) (by omega)
      have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v) (by omega)) hw' hr
      have hstepT : ∀ t (ht : t < a),
          (raysA.getD (2 * v) []).getD t 0 ∈ C ∧
          (raysA.getD (2 * v) []).getD (t + 1) 0 ∈ C ∧
          T.toSimpleGraph.Adj ((raysA.getD (2 * v) []).getD t 0)
            ((raysA.getD (2 * v) []).getD (t + 1) 0) := fun t ht => by
        refine ⟨?_, (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, hv, Or.inr (Or.inl ⟨t, ht, rfl⟩)⟩, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrA_0 (2 * v) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv, Or.inl rfl⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩)⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact hp.2.2.2.2.2.2.1 t (by omega)
      rcases (mem_forkPathEdges_iff ha).mp hS with ⟨ha1, heq⟩ | ⟨ha2, heq | ⟨t, ht1, ht2,
        heq⟩ | heq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrA_0 (2 * v) (by omega), hcv_s1 v hv],
          by rw [hcv_rA1 v hv 0 (by omega)]; simp [ha1]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrA_0 (2 * v) (by omega), hcv_s1 v hv],
          by rw [hcv_rA1 v hv 0 (by omega)]; simp only [show 0 + 1 < a by omega, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT t (by omega)
        have hcv1 := hcv_rA1 v hv (t - 1) (by omega)
        simp only [show t - 1 + 1 = t by omega, show t < a by omega, ↓reduceIte] at hcv1
        exact ⟨_, _, h1, h2, h3, hcv1,
          by rw [hcv_rA1 v hv t (by omega)]; simp only [ht2, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT (a - 1) (by omega)
        have hcv1 := hcv_rA1 v hv (a - 2) (by omega)
        simp only [show a - 2 + 1 = a - 1 by omega, show a - 1 < a by omega, ↓reduceIte] at hcv1
        have hcv2 := hcv_rA1 v hv (a - 1) (by omega)
        simp only [show ¬(a - 1 + 1 < a) by omega, ↓reduceIte] at hcv2
        exact ⟨_, _, h1, h2, h3, hcv1, hcv2⟩
    · obtain ⟨w, hw', hr, hl, _⟩ := hrB_props (2 * v) (by omega)
      have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v) (by omega)) hw' hr
      have hstepT : ∀ t (ht : t < b),
          (raysB.getD (2 * v) []).getD t 0 ∈ C ∧
          (raysB.getD (2 * v) []).getD (t + 1) 0 ∈ C ∧
          T.toSimpleGraph.Adj ((raysB.getD (2 * v) []).getD t 0)
            ((raysB.getD (2 * v) []).getD (t + 1) 0) := fun t ht => by
        refine ⟨?_, (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))⟩, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrB_0 (2 * v) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv, Or.inl rfl⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩))⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact hp.2.2.2.2.2.2.1 t (by omega)
      rcases (mem_forkPathEdges_iff hb).mp hM with ⟨hb1, heq⟩ | ⟨hb2, heq | ⟨t, ht1, ht2,
        heq⟩ | heq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrB_0 (2 * v) (by omega), hcv_s1 v hv],
          by rw [hcv_rB1 v hv 0 (by omega)]; simp [hb1]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrB_0 (2 * v) (by omega), hcv_s1 v hv],
          by rw [hcv_rB1 v hv 0 (by omega)]; simp only [show 0 + 1 < b by omega, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT t (by omega)
        have hcv1 := hcv_rB1 v hv (t - 1) (by omega)
        simp only [show t - 1 + 1 = t by omega, show t < b by omega, ↓reduceIte] at hcv1
        exact ⟨_, _, h1, h2, h3, hcv1,
          by rw [hcv_rB1 v hv t (by omega)]; simp only [ht2, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT (b - 1) (by omega)
        have hcv1 := hcv_rB1 v hv (b - 2) (by omega)
        simp only [show b - 2 + 1 = b - 1 by omega, show b - 1 < b by omega, ↓reduceIte] at hcv1
        have hcv2 := hcv_rB1 v hv (b - 1) (by omega)
        simp only [show ¬(b - 1 + 1 < b) by omega, ↓reduceIte] at hcv2
        exact ⟨_, _, h1, h2, h3, hcv1, hcv2⟩
    · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v + 1) (by omega)
      have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v + 1) (by omega)) hw' hr
      have hstepT : ∀ t (ht : t < a),
          (raysA.getD (2 * v + 1) []).getD t 0 ∈ C ∧
          (raysA.getD (2 * v + 1) []).getD (t + 1) 0 ∈ C ∧
          T.toSimpleGraph.Adj ((raysA.getD (2 * v + 1) []).getD t 0)
            ((raysA.getD (2 * v + 1) []).getD (t + 1) 0) := fun t ht => by
        refine ⟨?_, (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))))⟩, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrA_0 (2 * v + 1) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv,
              Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t -
                1, by omega, by congr 1; omega⟩))))⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact hp.2.2.2.2.2.2.1 t (by omega)
      rcases (mem_forkPathEdges_iff ha).mp hB with ⟨ha1, heq⟩ | ⟨ha2, heq | ⟨t, ht1, ht2,
        heq⟩ | heq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrA_0 (2 * v + 1) (by omega), hcv_s2 v hv],
          by rw [hcv_rA2 v hv 0 (by omega)]; simp [ha1]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrA_0 (2 * v + 1) (by omega), hcv_s2 v hv],
          by rw [hcv_rA2 v hv 0 (by omega)]; simp only [show 0 + 1 < a by omega, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT t (by omega)
        have hcv1 := hcv_rA2 v hv (t - 1) (by omega)
        simp only [show t - 1 + 1 = t by omega, show t < a by omega, ↓reduceIte] at hcv1
        exact ⟨_, _, h1, h2, h3, hcv1,
          by rw [hcv_rA2 v hv t (by omega)]; simp only [ht2, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT (a - 1) (by omega)
        have hcv1 := hcv_rA2 v hv (a - 2) (by omega)
        simp only [show a - 2 + 1 = a - 1 by omega, show a - 1 < a by omega, ↓reduceIte] at hcv1
        have hcv2 := hcv_rA2 v hv (a - 1) (by omega)
        simp only [show ¬(a - 1 + 1 < a) by omega, ↓reduceIte] at hcv2
        exact ⟨_, _, h1, h2, h3, hcv1, hcv2⟩
    · obtain ⟨w, hw', hr, hl, _⟩ := hrB_props (2 * v + 1) (by omega)
      have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v + 1) (by omega)) hw' hr
      have hstepT : ∀ t (ht : t < b),
          (raysB.getD (2 * v + 1) []).getD t 0 ∈ C ∧
          (raysB.getD (2 * v + 1) []).getD (t + 1) 0 ∈ C ∧
          T.toSimpleGraph.Adj ((raysB.getD (2 * v + 1) []).getD t 0)
            ((raysB.getD (2 * v + 1) []).getD (t + 1) 0) := fun t ht => by
        refine ⟨?_, (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩))))⟩, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrB_0 (2 * v + 1) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv,
              Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t -
                1, by omega, by congr 1; omega⟩))))⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact hp.2.2.2.2.2.2.1 t (by omega)
      rcases (mem_forkPathEdges_iff hb).mp hL with ⟨hb1, heq⟩ | ⟨hb2, heq | ⟨t, ht1, ht2,
        heq⟩ | heq⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrB_0 (2 * v + 1) (by omega), hcv_s2 v hv],
          by rw [hcv_rB2 v hv 0 (by omega)]; simp [hb1]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT 0 (by omega)
        exact ⟨_, _, h1, h2, h3, by rw [hrB_0 (2 * v + 1) (by omega), hcv_s2 v hv],
          by rw [hcv_rB2 v hv 0 (by omega)]; simp only [show 0 + 1 < b by omega, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT t (by omega)
        have hcv1 := hcv_rB2 v hv (t - 1) (by omega)
        simp only [show t - 1 + 1 = t by omega, show t < b by omega, ↓reduceIte] at hcv1
        exact ⟨_, _, h1, h2, h3, hcv1,
          by rw [hcv_rB2 v hv t (by omega)]; simp only [ht2, ↓reduceIte]⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨h1, h2, h3⟩ := hstepT (b - 1) (by omega)
        have hcv1 := hcv_rB2 v hv (b - 2) (by omega)
        simp only [show b - 2 + 1 = b - 1 by omega, show b - 1 < b by omega, ↓reduceIte] at hcv1
        have hcv2 := hcv_rB2 v hv (b - 1) (by omega)
        simp only [show ¬(b - 1 + 1 < b) by omega, ↓reduceIte] at hcv2
        exact ⟨_, _, h1, h2, h3, hcv1, hcv2⟩
  intro q₁ q₂ hadj
  rcases Graph.toSimpleGraph_adj.mp hadj with ⟨_, h1 | h2⟩
  · exact hdir q₁ q₂ h1
  · obtain ⟨x, y, hx, hy, hxy, hcx, hcy⟩ := hdir q₂ q₁ h2
    exact ⟨y, x, hy, hx, hxy.symm, hcy, hcx⟩

private theorem forkCore_cross_src_aux {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hsrc_get : ∀ idx (hidx : idx < 2 * (2 * k * (2 * k))),
      sources.getD idx 0 = sources[idx]'(by rw [hw.hsrc_len]; omega))
    (hsrc_mem_i : ∀ idx < 2 * (2 * k * (2 * k)), sources.getD idx 0 ∈ T.vertices)
    (hrA_props : ∀ idx < 2 * (2 * k * (2 * k)),
      ∃ w, w ∈ T.vertices ∧ rayEndLen T (sources.getD idx 0) w = some (raysA.getD idx []) ∧
        (raysA.getD idx []).length = a + 1)
    (hrB_props : ∀ idx < 2 * (2 * k * (2 * k)),
      ∃ w, w ∈ T.vertices ∧ rayEndLen T (sources.getD idx 0) w = some (raysB.getD idx []) ∧
        (raysB.getD idx []).length = b + 1 ∧ raysB.getD idx [] ≠ raysA.getD idx [])
    (hrA_0 : ∀ idx < 2 * (2 * k * (2 * k)),
      (raysA.getD idx []).getD 0 0 = sources.getD idx 0)
    (hrB_0 : ∀ idx < 2 * (2 * k * (2 * k)),
      (raysB.getD idx []).getD 0 0 = sources.getD idx 0) :
    ∀ z y, z ∈ T.vertices → z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) → T.toSimpleGraph.Adj z y →
      y ∈ sources := by
  intro z y hz hzn hy hzy
  have hnot_tail_A : ∀ idx (hidx : idx < 2 * (2 * k * (2 * k))) t (ht : t < a),
      y = (raysA.getD idx []).getD (t + 1) 0 → False := by
    intro idx hidx t ht rfl
    obtain ⟨w, hw', hr, hl⟩ := hrA_props idx hidx
    have hyz := hzy.symm
    rw [List.getD_eq_getElem _ 0 (by omega)] at hyz
    rcases rayEndLen_tail_nbr_cases hT (hsrc_mem_i idx hidx) hw' hr (by omega)
      (by omega) hz hyz with hz_eq | ⟨hnext, hz_eq⟩
    · apply hzn
      rw [hz_eq, ← List.getD_eq_getElem _ 0 (by omega)]
      rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
      · by_cases ht0 : t = 0
        · subst ht0; rw [show 0 + 1 - 1 = 0 by omega, hrA_0 (2 * v) (by omega)]
          exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, by omega, Or.inl rfl⟩
        · exact (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, by omega, Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩)⟩
      · by_cases ht0 : t = 0
        · subst ht0; rw [show 0 + 1 - 1 = 0 by omega, hrA_0 (2 * v + 1) (by omega)]
          exact (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, by omega, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t -
              1, by omega, by congr 1; omega⟩))))⟩
    · apply hzn
      rw [hz_eq, ← List.getD_eq_getElem _ 0 (by omega)]
      rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
      · exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, by omega, Or.inr (Or.inl ⟨t +
          1, by omega, rfl⟩)⟩
      · exact (forkWitness_mem_coreVerts_iff hw _).mpr
          ⟨v, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t + 1, by omega, rfl⟩))))⟩
  have hnot_tail_B : ∀ idx (hidx : idx < 2 * (2 * k * (2 * k))) t (ht : t < b),
      y = (raysB.getD idx []).getD (t + 1) 0 → False := by
    intro idx hidx t ht rfl
    obtain ⟨w, hw', hr, hl, _⟩ := hrB_props idx hidx
    have hyz := hzy.symm
    rw [List.getD_eq_getElem _ 0 (by omega)] at hyz
    rcases rayEndLen_tail_nbr_cases hT (hsrc_mem_i idx hidx) hw' hr (by omega)
      (by omega) hz hyz with hz_eq | ⟨hnext, hz_eq⟩
    · apply hzn
      rw [hz_eq, ← List.getD_eq_getElem _ 0 (by omega)]
      rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
      · by_cases ht0 : t = 0
        · subst ht0; rw [show 0 + 1 - 1 = 0 by omega, hrB_0 (2 * v) (by omega)]
          exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, by omega, Or.inl rfl⟩
        · exact (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, by omega, Or.inr (Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩))⟩
      · by_cases ht0 : t = 0
        · subst ht0; rw [show 0 + 1 - 1 = 0 by omega, hrB_0 (2 * v + 1) (by omega)]
          exact (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, by omega, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t -
              1, by omega, by congr 1; omega⟩))))⟩
    · apply hzn
      rw [hz_eq, ← List.getD_eq_getElem _ 0 (by omega)]
      rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
      · exact (forkWitness_mem_coreVerts_iff hw _).mpr
          ⟨v, by omega, Or.inr (Or.inr (Or.inl ⟨t + 1, by omega, rfl⟩))⟩
      · exact (forkWitness_mem_coreVerts_iff hw _).mpr
          ⟨v, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t + 1, by omega, rfl⟩))))⟩
  rcases (forkWitness_mem_coreVerts_iff hw y).mp hy with
    ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
  · rw [hsrc_get (2 * v) (by omega)]; exact List.getElem_mem _
  · exact absurd rfl (hnot_tail_A (2 * v) (by omega) t ht)
  · exact absurd rfl (hnot_tail_B (2 * v) (by omega) t ht)
  · rw [hsrc_get (2 * v + 1) (by omega)]; exact List.getElem_mem _
  · exact absurd rfl (hnot_tail_A (2 * v + 1) (by omega) t ht)
  · exact absurd rfl (hnot_tail_B (2 * v + 1) (by omega) t ht)

/-- **Core Specification & 2-Block Bound (`forkCoreSpec_and_blocks`)** (`obs:iso_forks`,
`def:tau_caseF`): every `ForkWitness` induces a valid `QuotientCoreSpec T (forkQ k a b) coreMap`
whose `coreFracture` has `≤ 2` blocks at every vertex of `forkQ k a b`, AND every cross-edge
`(z, y)` (`z ∉ C`, `y ∈ C`) attaches at one of the `2 * N` designated sources `sources[idx]`. -/
theorem forkCoreSpec_and_blocks {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB) :
    ∃ hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB),
      (∀ q : {v // v ∈ (forkQ k a b).vertices}, (coreFracture hspec).numBlocks q ≤ 2) ∧
      (∀ z y, z ∈ T.vertices → z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
        y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) → T.toSimpleGraph.Adj z y →
        y ∈ sources) := by
  classical
  set N := 2 * k * (2 * k) with hN
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  let Q := forkQ k a b
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := le_trans ha hab
  have hN4 : 4 ≤ N := by rw [hN]; nlinarith
  have hNa : (2 * k * (2 * k)) * (a - 1) = N * (a - 1) := by rw [hN]
  have hNb : (2 * k * (2 * k)) * (b - 1) = N * (b - 1) := by rw [hN]
  have h2a : 2 * (2 * k * (2 * k)) * (a - 1) = N * (a - 1) + N * (a - 1) := by rw [hN]; ring
  have h2b : 2 * (2 * k * (2 * k)) * (b - 1) = N * (b - 1) + N * (b - 1) := by rw [hN]; ring
  have h2Na : 2 * N * (a - 1) = N * (a - 1) + N * (a - 1) := by ring
  have h2Nb : 2 * N * (b - 1) = N * (b - 1) + N * (b - 1) := by ring
  have hsrc_get : ∀ idx (hidx : idx < 2 * N), sources.getD idx 0 =
    sources[idx]'(by rw [hw.hsrc_len]; omega) :=
    fun idx hidx => List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)
  have hsrc_mem_i : ∀ idx < 2 * N, sources.getD idx 0 ∈ T.vertices := fun idx hidx => by
    rw [hsrc_get idx hidx]; exact hw.hsrc_mem _ (List.getElem_mem _)
  have hsrc_fork_i : ∀ idx (hidx : idx < 2 * N),
      IsABFork T.induced a b ⟨sources.getD idx 0, hsrc_mem_i idx hidx⟩ := fun idx hidx => by
    have hm : sources.getD idx 0 ∈ sources := by rw [hsrc_get idx hidx]; exact List.getElem_mem _
    exact hw.hsrc_fork _ hm
  have hsrc_inj : ∀ i₁ i₂, i₁ < 2 * N → i₂ < 2 * N →
      sources.getD i₁ 0 = sources.getD i₂ 0 → i₁ = i₂ := fun i₁ i₂ h1 h2 heq => by
    rw [hsrc_get i₁ h1, hsrc_get i₂ h2] at heq
    exact hw.hsrc_nodup.getElem_inj_iff.mp heq
  -- Helper: no two distinct designated sources are adjacent in `T` (`obs_sources_nonadjacent`)!
  have hsrc_nonadj : ∀ i₁ i₂, i₁ < 2 * N → i₂ < 2 * N →
      ¬T.toSimpleGraph.Adj (sources.getD i₁ 0) (sources.getD i₂ 0) := by
    intro i₁ i₂ h1 h2 hadj
    have hne12 : i₁ ≠ i₂ := fun h => by subst h; exact T.toSimpleGraph.loopless.irrefl _ hadj
    -- Pick a third index `i₃ < 2 * N` distinct from `i₁` and `i₂` (since `2 * N ≥ 8`).
    have hex3 : ∃ i₃ < 2 * N, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
      by_cases h0 : 0 ≠ i₁ ∧ 0 ≠ i₂
      · exact ⟨0, by omega, h0.1, h0.2⟩
      · by_cases h1' : 1 ≠ i₁ ∧ 1 ≠ i₂
        · exact ⟨1, by omega, h1'.1, h1'.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    rcases hex3 with ⟨i₃, h3, h31, h32⟩
    have hf1 := hsrc_fork_i i₁ h1
    have hf2 := hsrc_fork_i i₂ h2
    have hf3 := hsrc_fork_i i₃ h3
    exact obs_sources_nonadjacent hT ⟨hf1.2.2.1, hf1.2.2.2.1⟩ ⟨hf2.2.2.1, hf2.2.2.2.1⟩
      ⟨hf3.2.2.1, hf3.2.2.2.1⟩
      (fun h => hne12 (hsrc_inj i₁ i₂ h1 h2 (congrArg Subtype.val h)))
      (fun h => h31.symm (hsrc_inj i₁ i₃ h1 h3 (congrArg Subtype.val h)))
      (fun h => h32.symm (hsrc_inj i₂ i₃ h2 h3 (congrArg Subtype.val h))) hadj
  -- Clean ray accessors for `raysA` and `raysB`.
  have hrA_props : ∀ idx (hidx : idx < 2 * N),
      ∃ w, w ∈ T.vertices ∧ rayEndLen T (sources.getD idx 0) w = some (raysA.getD idx []) ∧
        (raysA.getD idx []).length = a + 1 := fun idx hidx => by
    obtain ⟨w, hwn, hrel, hlen⟩ := hw.hrayA_at idx hidx
    exact ⟨w, ((mem_treeNbrs_iff T _ _).mp hwn).1, hrel, hlen⟩
  have hrB_props : ∀ idx (hidx : idx < 2 * N),
      ∃ w, w ∈ T.vertices ∧ rayEndLen T (sources.getD idx 0) w = some (raysB.getD idx []) ∧
        (raysB.getD idx []).length = b + 1 ∧ raysB.getD idx [] ≠ raysA.getD idx [] :=
          fun idx hidx => by
    obtain ⟨w, hwn, hrel, hlen, hne⟩ := hw.hrayB_at idx hidx
    exact ⟨w, ((mem_treeNbrs_iff T _ _).mp hwn).1, hrel, hlen, hne⟩
  -- For a fixed `idx < 2 * N`, the step-1 vertices `wA` and `wB` of `raysA[idx]` and `raysB[idx]`
  -- are DISTINCT (else `rayEndLen` would return the exact same list!).
  have hAB_head_ne : ∀ idx (hidx : idx < 2 * N) (wA wB : ℕ),
      rayEndLen T (sources.getD idx 0) wA = some (raysA.getD idx []) →
      rayEndLen T (sources.getD idx 0) wB = some (raysB.getD idx []) → wA ≠ wB := by
    intro idx hidx wA wB hA hB heq
    subst heq
    have := hA.symm.trans hB
    exact (hw.hrayB_at idx hidx).choose_spec.2.2.2 (Option.some.inj this).symm
  -- Pairwise disjointness of all `2 * N` raysA, `2 * N` raysB (on indices `≥ 1`), and all sources!
  have htail_ne_src : ∀ (idx₁ idx₂ : ℕ) (h1 : idx₁ < 2 * N) (h2 : idx₂ < 2 * N),
      (∀ t < a, (raysA.getD idx₁ []).getD (t + 1) 0 ≠ sources.getD idx₂ 0) ∧
      (∀ t < b, (raysB.getD idx₁ []).getD (t + 1) 0 ≠ sources.getD idx₂ 0) := by
    intro idx₁ idx₂ h1 h2
    obtain ⟨wA, hwA, hrA, hlA⟩ := hrA_props idx₁ h1
    obtain ⟨wB, hwB, hrB, hlB, _⟩ := hrB_props idx₁ h1
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [List.getD_eq_getElem _ 0 (by omega)]
      exact rayEndLen_tail_ne_source hT (hsrc_mem_i idx₁ h1) hwA (hsrc_mem_i idx₂ h2) hrA
        (hsrc_fork_i idx₂ h2).2.2.1 (by omega) (by omega)
    · rw [List.getD_eq_getElem _ 0 (by omega)]
      exact rayEndLen_tail_ne_source hT (hsrc_mem_i idx₁ h1) hwB (hsrc_mem_i idx₂ h2) hrB
        (hsrc_fork_i idx₂ h2).2.2.1 (by omega) (by omega)
  have hAA_disj : ∀ i₁ i₂ t₁ t₂, i₁ < 2 * N → i₂ < 2 * N → t₁ < a → t₂ < a →
      (raysA.getD i₁ []).getD (t₁ + 1) 0 = (raysA.getD i₂ []).getD (t₂ + 1) 0 →
      i₁ = i₂ ∧ t₁ = t₂ := by
    intro i₁ i₂ t₁ t₂ h1 h2 ht1 ht2 heq
    obtain ⟨w₁, hw₁, hr₁, hl₁⟩ := hrA_props i₁ h1
    obtain ⟨w₂, hw₂, hr₂, hl₂⟩ := hrA_props i₂ h2
    rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)] at heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hnd := (rayEndLen_eq_some_props hT (hsrc_mem_i i₁ h1) hw₁ hr₁).2.2.1
      have := hnd.getElem_inj_iff.mp heq
      exact ⟨rfl, by omega⟩
    · exfalso
      exact rayEndLen_disjoint_of_ne hT (hsrc_mem_i i₁ h1) hw₁ (hsrc_mem_i i₂ h2) hw₂ hr₁ hr₂
        (fun h => hi (hsrc_inj i₁ i₂ h1 h2 (Prod.mk.inj h).1))
        (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega) heq
  have hBB_disj : ∀ i₁ i₂ t₁ t₂, i₁ < 2 * N → i₂ < 2 * N → t₁ < b → t₂ < b →
      (raysB.getD i₁ []).getD (t₁ + 1) 0 = (raysB.getD i₂ []).getD (t₂ + 1) 0 →
      i₁ = i₂ ∧ t₁ = t₂ := by
    intro i₁ i₂ t₁ t₂ h1 h2 ht1 ht2 heq
    obtain ⟨w₁, hw₁, hr₁, hl₁, _⟩ := hrB_props i₁ h1
    obtain ⟨w₂, hw₂, hr₂, hl₂, _⟩ := hrB_props i₂ h2
    rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)] at heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hnd := (rayEndLen_eq_some_props hT (hsrc_mem_i i₁ h1) hw₁ hr₁).2.2.1
      have := hnd.getElem_inj_iff.mp heq
      exact ⟨rfl, by omega⟩
    · exfalso
      exact rayEndLen_disjoint_of_ne hT (hsrc_mem_i i₁ h1) hw₁ (hsrc_mem_i i₂ h2) hw₂ hr₁ hr₂
        (fun h => hi (hsrc_inj i₁ i₂ h1 h2 (Prod.mk.inj h).1))
        (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega) heq
  have hAB_disj : ∀ i₁ i₂ t₁ t₂, i₁ < 2 * N → i₂ < 2 * N → t₁ < a → t₂ < b →
      (raysA.getD i₁ []).getD (t₁ + 1) 0 ≠ (raysB.getD i₂ []).getD (t₂ + 1) 0 := by
    intro i₁ i₂ t₁ t₂ h1 h2 ht1 ht2 heq
    obtain ⟨w₁, hw₁, hr₁, hl₁⟩ := hrA_props i₁ h1
    obtain ⟨w₂, hw₂, hr₂, hl₂, _⟩ := hrB_props i₂ h2
    rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)] at heq
    have hne : (sources.getD i₁ 0, w₁) ≠ (sources.getD i₂ 0, w₂) := by
      intro h
      have hs := hsrc_inj i₁ i₂ h1 h2 (Prod.mk.inj h).1
      subst hs
      exact hAB_head_ne i₁ h1 w₁ w₂ hr₁ hr₂ (Prod.mk.inj h).2
    exact rayEndLen_disjoint_of_ne hT (hsrc_mem_i i₁ h1) hw₁ (hsrc_mem_i i₂ h2) hw₂ hr₁ hr₂
      hne (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega) heq
  -- Prove `C.Nodup`!
  have hnodup : C.Nodup := by
    dsimp only [C, coreMap, coreVerts_def, forkCoreMap_def]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [List.mem_range] at hv
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
      have hndA1 : ((List.range a).map fun t => (raysA.getD (2 * v) []).getD (t + 1) 0).Nodup :=
        List.nodup_map_iff_inj_on List.nodup_range |>.mpr fun t₁ ht₁ t₂ ht₂ h =>
          (hAA_disj (2 * v) (2 * v) t₁ t₂ (by omega) (by omega)
            (List.mem_range.mp ht₁) (List.mem_range.mp ht₂) h).2
      have hndB1 : ((List.range b).map fun t => (raysB.getD (2 * v) []).getD (t + 1) 0).Nodup :=
        List.nodup_map_iff_inj_on List.nodup_range |>.mpr fun t₁ ht₁ t₂ ht₂ h =>
          (hBB_disj (2 * v) (2 * v) t₁ t₂ (by omega) (by omega)
            (List.mem_range.mp ht₁) (List.mem_range.mp ht₂) h).2
      have hndA2 : ((List.range a).map fun t => (raysA.getD (2 * v + 1) []).getD (t + 1) 0).Nodup :=
        List.nodup_map_iff_inj_on List.nodup_range |>.mpr fun t₁ ht₁ t₂ ht₂ h =>
          (hAA_disj (2 * v + 1) (2 * v + 1) t₁ t₂ (by omega) (by omega)
            (List.mem_range.mp ht₁) (List.mem_range.mp ht₂) h).2
      have hndB2 : ((List.range b).map fun t => (raysB.getD (2 * v + 1) []).getD (t + 1) 0).Nodup :=
        List.nodup_map_iff_inj_on List.nodup_range |>.mpr fun t₁ ht₁ t₂ ht₂ h =>
          (hBB_disj (2 * v + 1) (2 * v + 1) t₁ t₂ (by omega) (by omega)
            (List.mem_range.mp ht₁) (List.mem_range.mp ht₂) h).2
      repeat rw [List.nodup_append]
      refine ⟨⟨⟨⟨⟨List.nodup_singleton _, hndA1, fun x hx y hy hxy => ?_⟩,
          hndB1, fun x hx y hy hxy => ?_⟩,
          List.nodup_singleton _, fun x hx y hy hxy => ?_⟩,
          hndA2, fun x hx y hy hxy => ?_⟩,
          hndB2, fun x hx y hy hxy => ?_⟩
      · simp only [List.mem_singleton, List.mem_map, List.mem_range] at hx hy
        rcases hx with rfl; rcases hy with ⟨t, ht, rfl⟩
        exact (htail_ne_src (2 * v) (2 * v) (by omega) (by omega)).1 t ht hxy.symm
      · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hx hy
        rcases hy with ⟨t₂, ht₂, rfl⟩
        rcases hx with rfl | ⟨t₁, ht₁, rfl⟩
        · exact (htail_ne_src (2 * v) (2 * v) (by omega) (by omega)).2 t₂ ht₂ hxy.symm
        · exact hAB_disj (2 * v) (2 * v) t₁ t₂ (by omega) (by omega) ht₁ ht₂ hxy
      · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hx hy
        rcases hy with rfl
        rcases hx with (rfl | ⟨t₁, ht₁, rfl⟩) | ⟨t₁, ht₁, rfl⟩
        · have := hsrc_inj (2 * v) (2 * v + 1) (by omega) (by omega) hxy; omega
        · exact (htail_ne_src (2 * v) (2 * v + 1) (by omega) (by omega)).1 t₁ ht₁ hxy
        · exact (htail_ne_src (2 * v) (2 * v + 1) (by omega) (by omega)).2 t₁ ht₁ hxy
      · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hx hy
        rcases hy with ⟨t₂, ht₂, rfl⟩
        rcases hx with ((rfl | ⟨t₁, ht₁, rfl⟩) | ⟨t₁, ht₁, rfl⟩) | rfl
        · exact (htail_ne_src (2 * v + 1) (2 * v) (by omega) (by omega)).1 t₂ ht₂ hxy.symm
        · have := (hAA_disj (2 * v) (2 * v + 1) t₁ t₂ (by omega) (by omega) ht₁ ht₂ hxy).1; omega
        · exact hAB_disj (2 * v + 1) (2 * v) t₂ t₁ (by omega) (by omega) ht₂ ht₁ hxy.symm
        · exact (htail_ne_src (2 * v + 1) (2 * v + 1) (by omega) (by omega)).1 t₂ ht₂ hxy.symm
      · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hx hy
        rcases hy with ⟨t₂, ht₂, rfl⟩
        rcases hx with (((rfl | ⟨t₁, ht₁, rfl⟩) | ⟨t₁, ht₁, rfl⟩) | rfl) | ⟨t₁, ht₁, rfl⟩
        · exact (htail_ne_src (2 * v + 1) (2 * v) (by omega) (by omega)).2 t₂ ht₂ hxy.symm
        · exact hAB_disj (2 * v) (2 * v + 1) t₁ t₂ (by omega) (by omega) ht₁ ht₂ hxy
        · have := (hBB_disj (2 * v) (2 * v + 1) t₁ t₂ (by omega) (by omega) ht₁ ht₂ hxy).1; omega
        · exact (htail_ne_src (2 * v + 1) (2 * v + 1) (by omega) (by omega)).2 t₂ ht₂ hxy.symm
        · exact hAB_disj (2 * v + 1) (2 * v + 1) t₁ t₂ (by omega) (by omega) ht₁ ht₂ hxy
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_range] at hi hj
      simp only [List.getElem_range]
      intro x hx1 hx2
      simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton,
        List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx1 hx2
      rcases hx1 with (((((rfl | ⟨t₁, ht₁, rfl⟩) | ⟨t₁, ht₁, rfl⟩) | rfl) | ⟨t₁, ht₁, rfl⟩) |
          ⟨t₁, ht₁, rfl⟩) <;>
        rcases hx2 with (((((heq | ⟨t₂, ht₂, heq⟩) | ⟨t₂, ht₂, heq⟩) | heq) | ⟨t₂, ht₂, heq⟩) |
          ⟨t₂, ht₂, heq⟩)
      all_goals try (have := hsrc_inj _ _ (by omega) (by omega) heq; omega)
      all_goals try (exact (htail_ne_src _ _ (by omega) (by omega)).1 _ (by assumption) heq)
      all_goals try (exact (htail_ne_src _ _ (by omega) (by omega)).2 _ (by assumption) heq)
      all_goals try (have :=
        (hAA_disj _ _ _ _ (by omega) (by omega) (by assumption) (by assumption) heq).1; omega)
      all_goals try (have :=
        (hBB_disj _ _ _ _ (by omega) (by omega) (by assumption) (by assumption) heq).1; omega)
      all_goals try
        exact hAB_disj _ _ _ _ (by omega) (by omega) (by assumption) (by assumption) heq
      all_goals
        exact hAB_disj _ _ _ _ (by omega) (by omega) (by assumption) (by assumption) heq.symm
  -- Helper lemmas for `coreVal coreMap` on each of the 6 vertex types!
  have hcv_s1 : ∀ v (hv : v < N), coreVal coreMap (sources.getD (2 * v) 0) = forkV1 v :=
    fun v hv => coreVal_eq_of_mem hnodup (by
      dsimp only [coreMap, forkCoreMap_def]; rw [List.mem_flatMap]
      exact ⟨v, List.mem_range.mpr hv, by simp⟩)
  have hcv_s2 : ∀ v (hv : v < N), coreVal coreMap (sources.getD (2 * v + 1) 0) = forkV2 v :=
    fun v hv => coreVal_eq_of_mem hnodup (by
      dsimp only [coreMap, forkCoreMap_def]; rw [List.mem_flatMap]
      exact ⟨v, List.mem_range.mpr hv, by simp⟩)
  have hcv_rA1 : ∀ v (hv : v < N) t (ht : t < a),
      coreVal coreMap ((raysA.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v := fun v hv t ht =>
    coreVal_eq_of_mem hnodup (by
      dsimp only [coreMap, forkCoreMap_def]; rw [List.mem_flatMap]
      refine ⟨v, List.mem_range.mpr hv, ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))))
  have hcv_rB1 : ∀ v (hv : v < N) t (ht : t < b),
      coreVal coreMap ((raysB.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v := fun v hv t ht =>
    coreVal_eq_of_mem hnodup (by
      dsimp only [coreMap, forkCoreMap_def]; rw [List.mem_flatMap]
      refine ⟨v, List.mem_range.mpr hv, ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))))
  have hcv_rA2 : ∀ v (hv : v < N) t (ht : t < a),
      coreVal coreMap ((raysA.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v := fun v hv t ht =>
    coreVal_eq_of_mem hnodup (by
      dsimp only [coreMap, forkCoreMap_def]; rw [List.mem_flatMap]
      refine ⟨v, List.mem_range.mpr hv, ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨t, ht, rfl⟩))
  have hcv_rB2 : ∀ v (hv : v < N) t (ht : t < b),
      coreVal coreMap ((raysB.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v := fun v hv t ht =>
    coreVal_eq_of_mem hnodup (by
      dsimp only [coreMap, forkCoreMap_def]; rw [List.mem_flatMap]
      refine ⟨v, List.mem_range.mpr hv, ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨t, ht, rfl⟩)
  -- Helper: `raysA[idx][0] = sources[idx]` and `raysB[idx][0] = sources[idx]`.
  have hrA_0 : ∀ idx (hidx : idx < 2 * N), (raysA.getD idx []).getD 0 0 = sources.getD idx 0 := by
    intro idx hidx
    obtain ⟨w, hw', hr, hl⟩ := hrA_props idx hidx
    have hp := rayEndLen_eq_some_props hT (hsrc_mem_i idx hidx) hw' hr
    rw [List.getD_eq_getElem _ 0 (by omega)]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hp.2.2.2.2.1)
  have hrB_0 : ∀ idx (hidx : idx < 2 * N), (raysB.getD idx []).getD 0 0 = sources.getD idx 0 := by
    intro idx hidx
    obtain ⟨w, hw', hr, hl, _⟩ := hrB_props idx hidx
    have hp := rayEndLen_eq_some_props hT (hsrc_mem_i idx hidx) hw' hr
    rw [List.getD_eq_getElem _ 0 (by omega)]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hp.2.2.2.2.1)
  have hcore_sub_T : ∀ x ∈ C, x ∈ T.vertices := by
    intro x hx
    rcases (forkWitness_mem_coreVerts_iff hw x).mp hx with
      ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact hsrc_mem_i (2 * v) (by omega)
    · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v) (by omega)
      rw [List.getD_eq_getElem _ 0 (by omega)]
      exact (rayEndLen_eq_some_props hT (hsrc_mem_i _ (by omega)) hw' hr).2.2.2.1 _
        (List.getElem_mem _)
    · obtain ⟨w, hw', hr, hl, _⟩ := hrB_props (2 * v) (by omega)
      rw [List.getD_eq_getElem _ 0 (by omega)]
      exact (rayEndLen_eq_some_props hT (hsrc_mem_i _ (by omega)) hw' hr).2.2.2.1 _
        (List.getElem_mem _)
    · exact hsrc_mem_i (2 * v + 1) (by omega)
    · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v + 1) (by omega)
      rw [List.getD_eq_getElem _ 0 (by omega)]
      exact (rayEndLen_eq_some_props hT (hsrc_mem_i _ (by omega)) hw' hr).2.2.2.1 _
        (List.getElem_mem _)
    · obtain ⟨w, hw', hr, hl, _⟩ := hrB_props (2 * v + 1) (by omega)
      rw [List.getD_eq_getElem _ 0 (by omega)]
      exact (rayEndLen_eq_some_props hT (hsrc_mem_i _ (by omega)) hw' hr).2.2.2.1 _
        (List.getElem_mem _)
  -- Exact edge classification inside `T[C]`!
  have hedge_C_cases : ∀ x y, x ∈ C → y ∈ C → T.toSimpleGraph.Adj x y →
      (∃ idx < 2 * N, ∃ t < a,
        (x = (raysA.getD idx []).getD t 0 ∧ y = (raysA.getD idx []).getD (t + 1) 0) ∨
        (x = (raysA.getD idx []).getD (t + 1) 0 ∧ y = (raysA.getD idx []).getD t 0)) ∨
      (∃ idx < 2 * N, ∃ t < b,
        (x = (raysB.getD idx []).getD t 0 ∧ y = (raysB.getD idx []).getD (t + 1) 0) ∨
        (x = (raysB.getD idx []).getD (t + 1) 0 ∧ y = (raysB.getD idx []).getD t 0)) := by
    intro x y hx hy hxy
    have hxV : x ∈ T.vertices := hcore_sub_T x hx
    have hyV : y ∈ T.vertices := hcore_sub_T y hy
    have hcase_rayA : ∀ idx (hidx : idx < 2 * N) t (ht : t < a),
        x = (raysA.getD idx []).getD (t + 1) 0 →
        (∃ t' < a,
          (x = (raysA.getD idx []).getD t' 0 ∧ y = (raysA.getD idx []).getD (t' + 1) 0) ∨
          (x = (raysA.getD idx []).getD (t' + 1) 0 ∧ y = (raysA.getD idx []).getD t' 0)) := by
      intro idx hidx t ht rfl
      obtain ⟨w, hw', hr, hl⟩ := hrA_props idx hidx
      rw [List.getD_eq_getElem _ 0 (by omega)] at hxy
      rcases rayEndLen_tail_nbr_cases hT (hsrc_mem_i idx hidx) hw' hr (by omega)
        (by omega) hyV hxy with
          hy_prev | ⟨hnext, hy_next⟩
      · refine ⟨t, ht, Or.inr ⟨rfl, ?_⟩⟩
        rw [hy_prev, List.getD_eq_getElem _ 0 (by omega)]; congr 1
      · refine ⟨t + 1, by omega, Or.inl ⟨rfl, ?_⟩⟩
        rw [hy_next, List.getD_eq_getElem _ 0 (by omega)]
    have hcase_rayB : ∀ idx (hidx : idx < 2 * N) t (ht : t < b),
        x = (raysB.getD idx []).getD (t + 1) 0 →
        (∃ t' < b,
          (x = (raysB.getD idx []).getD t' 0 ∧ y = (raysB.getD idx []).getD (t' + 1) 0) ∨
          (x = (raysB.getD idx []).getD (t' + 1) 0 ∧ y = (raysB.getD idx []).getD t' 0)) := by
      intro idx hidx t ht rfl
      obtain ⟨w, hw', hr, hl, _⟩ := hrB_props idx hidx
      rw [List.getD_eq_getElem _ 0 (by omega)] at hxy
      rcases rayEndLen_tail_nbr_cases hT (hsrc_mem_i idx hidx) hw' hr (by omega)
        (by omega) hyV hxy with
          hy_prev | ⟨hnext, hy_next⟩
      · refine ⟨t, ht, Or.inr ⟨rfl, ?_⟩⟩
        rw [hy_prev, List.getD_eq_getElem _ 0 (by omega)]; congr 1
      · refine ⟨t + 1, by omega, Or.inl ⟨rfl, ?_⟩⟩
        rw [hy_next, List.getD_eq_getElem _ 0 (by omega)]
    have hcase_srcA : ∀ idx₁ (h1 : idx₁ < 2 * N) idx₂ (h2 : idx₂ < 2 * N) t (ht : t < a),
        x = sources.getD idx₁ 0 → y = (raysA.getD idx₂ []).getD (t + 1) 0 →
        ∃ t' < a, x = (raysA.getD idx₂ []).getD t' 0 ∧
          y = (raysA.getD idx₂ []).getD (t' + 1) 0 := by
      intro idx₁ h1 idx₂ h2 t ht rfl rfl
      obtain ⟨w, hw', hr, hl⟩ := hrA_props idx₂ h2
      have hxy' := hxy.symm
      rw [List.getD_eq_getElem _ 0 (by omega)] at hxy'
      rcases rayEndLen_tail_nbr_cases hT (hsrc_mem_i idx₂ h2) hw' hr (by omega) (by omega)
          hxV hxy' with hp | ⟨hn, hp⟩
      · by_cases ht0 : t = 0
        · subst ht0; refine ⟨0, ht, ?_, rfl⟩; rw [hp, List.getD_eq_getElem _ 0 (by omega)]
        · exfalso
          have hne := (htail_ne_src idx₂ idx₁ h2 h1).1 (t - 1) (by omega)
          rw [List.getD_eq_getElem _ 0 (by omega)] at hne
          have hi : (raysA.getD idx₂ [])[t - 1 + 1]'(by omega) =
              (raysA.getD idx₂ [])[t + 1 - 1]'(by omega) := by congr 1; omega
          exact hne (hi.trans hp.symm)
      · exfalso
        have hne := (htail_ne_src idx₂ idx₁ h2 h1).1 (t + 1) (by omega)
        rw [List.getD_eq_getElem _ 0 (by omega)] at hne
        exact hne hp.symm
    have hcase_srcB : ∀ idx₁ (h1 : idx₁ < 2 * N) idx₂ (h2 : idx₂ < 2 * N) t (ht : t < b),
        x = sources.getD idx₁ 0 → y = (raysB.getD idx₂ []).getD (t + 1) 0 →
        ∃ t' < b, x = (raysB.getD idx₂ []).getD t' 0 ∧
          y = (raysB.getD idx₂ []).getD (t' + 1) 0 := by
      intro idx₁ h1 idx₂ h2 t ht rfl rfl
      obtain ⟨w, hw', hr, hl, _⟩ := hrB_props idx₂ h2
      have hxy' := hxy.symm
      rw [List.getD_eq_getElem _ 0 (by omega)] at hxy'
      rcases rayEndLen_tail_nbr_cases hT (hsrc_mem_i idx₂ h2) hw' hr (by omega) (by omega)
          hxV hxy' with hp | ⟨hn, hp⟩
      · by_cases ht0 : t = 0
        · subst ht0; refine ⟨0, ht, ?_, rfl⟩; rw [hp, List.getD_eq_getElem _ 0 (by omega)]
        · exfalso
          have hne := (htail_ne_src idx₂ idx₁ h2 h1).2 (t - 1) (by omega)
          rw [List.getD_eq_getElem _ 0 (by omega)] at hne
          have hi : (raysB.getD idx₂ [])[t - 1 + 1]'(by omega) =
              (raysB.getD idx₂ [])[t + 1 - 1]'(by omega) := by congr 1; omega
          exact hne (hi.trans hp.symm)
      · exfalso
        have hne := (htail_ne_src idx₂ idx₁ h2 h1).2 (t + 1) (by omega)
        rw [List.getD_eq_getElem _ 0 (by omega)] at hne
        exact hne hp.symm
    rcases (forkWitness_mem_coreVerts_iff hw x).mp hx with
      ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · rcases (forkWitness_mem_coreVerts_iff hw y).mp hy with
        ⟨v', hv', rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
      · exact absurd hxy (hsrc_nonadj (2 * v) (2 * v') (by omega) (by omega))
      · obtain ⟨t', ht', h1, h2⟩ := hcase_srcA (2 * v) (by omega) (2 * v') (by omega) t ht rfl rfl
        exact Or.inl ⟨2 * v', by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨t', ht', h1, h2⟩ := hcase_srcB (2 * v) (by omega) (2 * v') (by omega) t ht rfl rfl
        exact Or.inr ⟨2 * v', by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
      · exact absurd hxy (hsrc_nonadj (2 * v) (2 * v' + 1) (by omega) (by omega))
      · obtain ⟨t', ht', h1, h2⟩ :=
          hcase_srcA (2 * v) (by omega) (2 * v' + 1) (by omega) t ht rfl rfl
        exact Or.inl ⟨2 * v' + 1, by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨t', ht', h1, h2⟩ :=
          hcase_srcB (2 * v) (by omega) (2 * v' + 1) (by omega) t ht rfl rfl
        exact Or.inr ⟨2 * v' + 1, by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
    · exact Or.inl ⟨2 * v, by omega, hcase_rayA (2 * v) (by omega) t ht rfl⟩
    · exact Or.inr ⟨2 * v, by omega, hcase_rayB (2 * v) (by omega) t ht rfl⟩
    · rcases (forkWitness_mem_coreVerts_iff hw y).mp hy with
        ⟨v', hv', rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
      · exact absurd hxy (hsrc_nonadj (2 * v + 1) (2 * v') (by omega) (by omega))
      · obtain ⟨t', ht', h1, h2⟩ :=
          hcase_srcA (2 * v + 1) (by omega) (2 * v') (by omega) t ht rfl rfl
        exact Or.inl ⟨2 * v', by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨t', ht', h1, h2⟩ :=
          hcase_srcB (2 * v + 1) (by omega) (2 * v') (by omega) t ht rfl rfl
        exact Or.inr ⟨2 * v', by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
      · exact absurd hxy (hsrc_nonadj (2 * v + 1) (2 * v' + 1) (by omega) (by omega))
      · obtain ⟨t', ht', h1, h2⟩ :=
          hcase_srcA (2 * v + 1) (by omega) (2 * v' + 1) (by omega) t ht rfl rfl
        exact Or.inl ⟨2 * v' + 1, by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨t', ht', h1, h2⟩ :=
          hcase_srcB (2 * v + 1) (by omega) (2 * v' + 1) (by omega) t ht rfl rfl
        exact Or.inr ⟨2 * v' + 1, by omega, t', ht', Or.inl ⟨h1, h2⟩⟩
    · exact Or.inl ⟨2 * v + 1, by omega, hcase_rayA (2 * v + 1) (by omega) t ht rfl⟩
    · exact Or.inr ⟨2 * v + 1, by omega, hcase_rayB (2 * v + 1) (by omega) t ht rfl⟩
  -- Helper: map any consecutive step along `raysA[idx]` or `raysB[idx]` to a `forkQ` edge!
  have hstep_A1 : ∀ v (hv : v < N) t (ht : t < a),
      Q.toSimpleGraph.Adj
        (coreVal coreMap ((raysA.getD (2 * v) []).getD t 0))
        (coreVal coreMap ((raysA.getD (2 * v) []).getD (t + 1) 0)) := by
    intro v hv t ht
    rw [hcv_rA1 v hv t ht]
    by_cases ht0 : t = 0
    · subst ht0; rw [hrA_0 (2 * v) (by omega), hcv_s1 v hv]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges (by
          rw [Nat.zero_add]; have := forkV1_lt hv; have := (forkSInt_bounds hv le_rfl h1).1; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inl rfl⟩))⟩)
      · exact forkQ_adj_of_mem_edges (by
          have := forkV1_lt hv; have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v)
          omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨by omega, rfl⟩))⟩)
    · have hprev := hcv_rA1 v hv (t - 1) (by omega)
      simp only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] at hprev
      rw [hprev]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges
          (fun h => by have := (forkSInt_inj (by omega) ht (by omega) h1 h).2; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
            ((mem_forkPathEdges_iff ha).mpr
              (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, by omega, h1, rfl⟩)⟩))⟩)
      · have hte : t = a - 1 := by omega
        subst hte
        exact forkQ_adj_of_mem_edges (by
          have := (forkSInt_bounds hv (by omega : 1 ≤ a - 1) ht).2
          have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v); omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))⟩)
  have hstep_B1 : ∀ v (hv : v < N) t (ht : t < b),
      Q.toSimpleGraph.Adj
        (coreVal coreMap ((raysB.getD (2 * v) []).getD t 0))
        (coreVal coreMap ((raysB.getD (2 * v) []).getD (t + 1) 0)) := by
    intro v hv t ht
    rw [hcv_rB1 v hv t ht]
    by_cases ht0 : t = 0
    · subst ht0; rw [hrB_0 (2 * v) (by omega), hcv_s1 v hv]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges (by
          rw [Nat.zero_add]; have := forkV1_lt hv
          have := (forkMInt_bounds (a := a) hv le_rfl h1).1; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
            ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inl rfl⟩)))⟩)
      · exact forkQ_adj_of_mem_edges (by
          have := forkV1_lt hv; have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v)
          omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
            ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨by omega, rfl⟩)))⟩)
    · have hprev := hcv_rB1 v hv (t - 1) (by omega)
      simp only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] at hprev
      rw [hprev]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges
          (fun h => by have := (forkMInt_inj (by omega) ht (by omega) h1 h).2; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
            ((mem_forkPathEdges_iff hb).mpr
              (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, by omega, h1, rfl⟩)⟩)))⟩)
      · have hte : t = b - 1 := by omega
        subst hte
        exact forkQ_adj_of_mem_edges (by
          have := (forkMInt_bounds (a := a) hv (by omega : 1 ≤ b - 1) ht).2
          have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v); omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl
            ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))⟩)
  have hstep_A2 : ∀ v (hv : v < N) t (ht : t < a),
      Q.toSimpleGraph.Adj
        (coreVal coreMap ((raysA.getD (2 * v + 1) []).getD t 0))
        (coreVal coreMap ((raysA.getD (2 * v + 1) []).getD (t + 1) 0)) := by
    intro v hv t ht
    rw [hcv_rA2 v hv t ht]
    by_cases ht0 : t = 0
    · subst ht0; rw [hrA_0 (2 * v + 1) (by omega), hcv_s2 v hv]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges (by
          rw [Nat.zero_add]; have := forkV2_lt hv
          have := (forkBInt_bounds (b := b) hv le_rfl h1).1; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inl rfl⟩))))⟩)
      · exact forkQ_adj_of_mem_edges (forkV1_ne_forkV2 v v).symm
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inl ⟨by omega, rfl⟩))))⟩)
    · have hprev := hcv_rA2 v hv (t - 1) (by omega)
      simp only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] at hprev
      rw [hprev]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges
          (fun h => by have := (forkBInt_inj (by omega) ht (by omega) h1 h).2; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr
              (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, by omega, h1, rfl⟩)⟩))))⟩)
      · have hte : t = a - 1 := by omega
        subst hte
        exact forkQ_adj_of_mem_edges (by
          have := (forkBInt_bounds (b := b) hv (by omega : 1 ≤ a - 1) ht).1
          have := forkV1_lt hv; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inl
            ((mem_forkPathEdges_iff ha).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)
  have hstep_B2 : ∀ v (hv : v < N) t (ht : t < b),
      Q.toSimpleGraph.Adj
        (coreVal coreMap ((raysB.getD (2 * v + 1) []).getD t 0))
        (coreVal coreMap ((raysB.getD (2 * v + 1) []).getD (t + 1) 0)) := by
    intro v hv t ht
    rw [hcv_rB2 v hv t ht]
    by_cases ht0 : t = 0
    · subst ht0; rw [hrB_0 (2 * v + 1) (by omega), hcv_s2 v hv]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges (by
          rw [Nat.zero_add]; have := forkV2_lt hv
          have := (forkLInt_bounds (a := a) hv le_rfl h1).1; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
            ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inl rfl⟩))))⟩)
      · exact forkQ_adj_of_mem_edges (by
          have := forkV2_lt hv; have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v)
          omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
            ((mem_forkPathEdges_iff hb).mpr (Or.inl ⟨by omega, rfl⟩))))⟩)
    · have hprev := hcv_rB2 v hv (t - 1) (by omega)
      simp only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] at hprev
      rw [hprev]
      split_ifs with h1
      · exact forkQ_adj_of_mem_edges
          (fun h => by have := (forkLInt_inj (by omega) ht (by omega) h1 h).2; omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
            ((mem_forkPathEdges_iff hb).mpr
              (Or.inr ⟨by omega, Or.inr (Or.inl ⟨t, by omega, h1, rfl⟩)⟩))))⟩)
      · have hte : t = b - 1 := by omega
        subst hte
        exact forkQ_adj_of_mem_edges (by
          have := (forkLInt_bounds (a := a) hv (by omega : 1 ≤ b - 1) ht).2
          have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v); omega)
          (forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr
            ((mem_forkPathEdges_iff hb).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩))))⟩)
  -- Helper: every `forkQ`-edge `(q₁, q₂)` has a preimage step `(x, y)` in `T[C]`!
  have hQ_pre : ∀ (q₁ q₂ : ℕ), Q.toSimpleGraph.Adj q₁ q₂ →
      ∃ x y, x ∈ C ∧ y ∈ C ∧ T.toSimpleGraph.Adj x y ∧
        coreVal coreMap x = q₁ ∧ coreVal coreMap y = q₂ :=
    forkCore_Q_pre_aux hT hw hsrc_mem_i hrA_props hrB_props hrA_0 hrB_0
      hcv_s1 hcv_s2 hcv_rA1 hcv_rB1 hcv_rA2 hcv_rB2
  -- Every cross-edge `(z, y)` (`z ∉ C`, `y ∈ C`) has `y ∈ sources`!
  have hcross_src : ∀ z y, z ∈ T.vertices → z ∉ C → y ∈ C → T.toSimpleGraph.Adj z y →
      y ∈ sources :=
    forkCore_cross_src_aux hT hw hsrc_get hsrc_mem_i hrA_props hrB_props hrA_0 hrB_0
  -- Build `hspec : QuotientCoreSpec T Q coreMap`!
  have hspec : QuotientCoreSpec T Q coreMap := by
    refine ⟨hnodup, hcore_sub_T, ?_, ?_, ?_, fun q₁ q₂ _ _ hadj => hQ_pre q₁ q₂ hadj, ?_, ?_, ?_⟩
    · -- `val_mem_Q`
      intro x hx
      rw [forkQ_mem_vertices_iff hk]
      rcases (forkWitness_mem_coreVerts_iff hw x).mp hx with
        ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
      · rw [hcv_s1 v hv]; exact Or.inl ⟨v, hv, Or.inl rfl⟩
      · rw [hcv_rA1 v hv t ht]; split_ifs with h1
        · exact Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 0, by omega, rfl⟩))))
      · rw [hcv_rB1 v hv t ht]; split_ifs with h1
        · exact Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 1, by omega, rfl⟩))))
      · rw [hcv_s2 v hv]; exact Or.inl ⟨v, hv, Or.inr rfl⟩
      · rw [hcv_rA2 v hv t ht]; split_ifs with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1, rfl⟩)))
        · exact Or.inl ⟨v, hv, Or.inl rfl⟩
      · rw [hcv_rB2 v hv t ht]; split_ifs with h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 2, by omega, rfl⟩))))
    · -- `edge_maps`
      intro u w hu hw' huw
      rcases hedge_C_cases u w hu hw' huw with ⟨idx, hidx, t, ht, hdir⟩ | ⟨idx, hidx, t, ht, hdir⟩
      · rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hstep_A1 v (by omega) t ht
          · exact (hstep_A1 v (by omega) t ht).symm
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hstep_A2 v (by omega) t ht
          · exact (hstep_A2 v (by omega) t ht).symm
      · rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hstep_B1 v (by omega) t ht
          · exact (hstep_B1 v (by omega) t ht).symm
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hstep_B2 v (by omega) t ht
          · exact (hstep_B2 v (by omega) t ht).symm
    · exact forkCore_edge_inj_aux hw hrA_0 hrB_0 hcv_s1 hcv_s2 hcv_rA1 hcv_rB1 hcv_rA2 hcv_rB2
        hedge_C_cases
    · -- `cross_inj`: every cross-edge hits `sources`, on which `coreVal` is injective!
      intro z y₁ y₂ hz hzn hy₁ hy₂ hzy₁ hzy₂ hcv
      have hs₁ := hcross_src z y₁ hz hzn hy₁ hzy₁
      have hs₂ := hcross_src z y₂ hz hzn hy₂ hzy₂
      obtain ⟨i₁, hi₁, hy₁e⟩ := List.getElem_of_mem hs₁
      obtain ⟨i₂, hi₂, hy₂e⟩ := List.getElem_of_mem hs₂
      have hi₁' : i₁ < 2 * N := by rw [← hw.hsrc_len]; exact hi₁
      have hi₂' : i₂ < 2 * N := by rw [← hw.hsrc_len]; exact hi₂
      rw [← hy₁e, ← hsrc_get i₁ hi₁'] at hcv ⊢
      rw [← hy₂e, ← hsrc_get i₂ hi₂'] at hcv ⊢
      rcases Nat.even_or_odd' i₁ with ⟨v₁, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' i₂ with ⟨v₂, rfl | rfl⟩
      · rw [hcv_s1 v₁ (by omega), hcv_s1 v₂ (by omega)] at hcv
        exact congrArg (fun i => sources.getD i 0) (by simp only [forkV1_def] at hcv; omega)
      · rw [hcv_s1 v₁ (by omega), hcv_s2 v₂ (by omega)] at hcv
        exact absurd hcv (forkV1_ne_forkV2 v₁ v₂)
      · rw [hcv_s2 v₁ (by omega), hcv_s1 v₂ (by omega)] at hcv
        exact absurd hcv.symm (forkV1_ne_forkV2 v₂ v₁)
      · rw [hcv_s2 v₁ (by omega), hcv_s2 v₂ (by omega)] at hcv
        exact congrArg (fun i => sources.getD i 0) (by simp only [forkV2_def] at hcv; omega)
    · -- `core_noIso`
      intro x hx
      rcases (forkWitness_mem_coreVerts_iff hw x).mp hx with
        ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
      · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v) (by omega)
        have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v) (by omega)) hw' hr
        refine ⟨(raysA.getD (2 * v) []).getD 1 0,
          (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv, Or.inr (Or.inl ⟨0, ha, rfl⟩)⟩, ?_⟩
        rw [← hrA_0 (2 * v) (by omega), List.getD_eq_getElem _ 0 (by omega),
          List.getD_eq_getElem _ 0 (by omega)]
        exact hp.2.2.2.2.2.2.1 0 (by omega)
      · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v) (by omega)
        have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v) (by omega)) hw' hr
        refine ⟨(raysA.getD (2 * v) []).getD t 0, ?_, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrA_0 (2 * v) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv, Or.inl rfl⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩)⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact (hp.2.2.2.2.2.2.1 t (by omega)).symm
      · obtain ⟨w, hw', hr, hl, _⟩ := hrB_props (2 * v) (by omega)
        have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v) (by omega)) hw' hr
        refine ⟨(raysB.getD (2 * v) []).getD t 0, ?_, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrB_0 (2 * v) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr ⟨v, hv, Or.inl rfl⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩))⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact (hp.2.2.2.2.2.2.1 t (by omega)).symm
      · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v + 1) (by omega)
        have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v + 1) (by omega)) hw' hr
        refine ⟨(raysA.getD (2 * v + 1) []).getD 1 0,
          (forkWitness_mem_coreVerts_iff hw _).mpr
            ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, ha, rfl⟩))))⟩, ?_⟩
        rw [← hrA_0 (2 * v + 1) (by omega), List.getD_eq_getElem _ 0 (by omega),
          List.getD_eq_getElem _ 0 (by omega)]
        exact hp.2.2.2.2.2.2.1 0 (by omega)
      · obtain ⟨w, hw', hr, hl⟩ := hrA_props (2 * v + 1) (by omega)
        have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v + 1) (by omega)) hw' hr
        refine ⟨(raysA.getD (2 * v + 1) []).getD t 0, ?_, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrA_0 (2 * v + 1) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t -
                1, by omega, by congr 1; omega⟩))))⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact (hp.2.2.2.2.2.2.1 t (by omega)).symm
      · obtain ⟨w, hw', hr, hl, _⟩ := hrB_props (2 * v + 1) (by omega)
        have hp := rayEndLen_eq_some_props hT (hsrc_mem_i (2 * v + 1) (by omega)) hw' hr
        refine ⟨(raysB.getD (2 * v + 1) []).getD t 0, ?_, ?_⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hrB_0 (2 * v + 1) (by omega)]
            exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact (forkWitness_mem_coreVerts_iff hw _).mpr
              ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t -
                1, by omega, by congr 1; omega⟩))))⟩
        · rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
          exact (hp.2.2.2.2.2.2.1 t (by omega)).symm
    · -- `T_noIso`
      intro x
      obtain ⟨w, hw', hr, hl⟩ := hrA_props 0 (by omega)
      have hp := rayEndLen_eq_some_props hT (hsrc_mem_i 0 (by omega)) hw' hr
      let s0 : {v // v ∈ T.vertices} := ⟨sources.getD 0 0, hsrc_mem_i 0 (by omega)⟩
      let w0 : {v // v ∈ T.vertices} :=
        ⟨(raysA.getD 0 [])[1]'(by omega), hp.2.2.2.1 _ (List.getElem_mem _)⟩
      have hadj0 : T.induced.Adj s0 w0 := by
        change T.toSimpleGraph.Adj (sources.getD 0 0) ((raysA.getD 0 [])[1]'(by omega))
        rw [← hrA_0 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
        exact hp.2.2.2.2.2.2.1 0 (by omega)
      by_cases hx0 : x = s0
      · exact ⟨w0, hx0 ▸ hadj0⟩
      · obtain ⟨wk⟩ := hT.1.preconnected x s0
        have hstep : ∀ {u v : {v // v ∈ T.vertices}}, T.induced.Walk u v → u ≠ v →
            ∃ z, T.induced.Adj u z := by
          intro u v p hne
          cases p with
          | nil => exact absurd rfl hne
          | cons hadj _ => exact ⟨_, hadj⟩
        exact hstep wk hx0
  -- Now prove `numBlocks ≤ 2` via `coreFracture_numBlocks_le` and reuse `hcross_src`!
  exact ⟨hspec,
    forkCore_numBlocks_aux hw hspec hnodup hcv_s1 hcv_s2 hcv_rA1 hcv_rB1 hcv_rA2 hcv_rB2,
    hcross_src⟩

end ForkWitnessSpec

end Papers.arxiv_2301_01696
