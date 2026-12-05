module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11740.Bitmap3D

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Global 3D Vertex-Contribution Decomposition Theorems

This module proves the global double-counting and Table 2 weighted-sum decomposition theorems for
Section 2.2 of Laky and Zavala (`arXiv:2311.11740`):

- Exact vertex-sum decompositions `sum_localV3D_eq`, `sum_localE3D_eq`, `sum_localF3D_eq`,
  `sum_localVox3D_eq`, `sum_localEC3D_eq`, `sum_localArea3D_eq`, `sum_localVolume3D_eq`, and
  `sum_localPerimeter3D_eq` over all $(h + 1)(w + 1)(d + 1)$ grid vertices of an arbitrary 3D
  binary field `B : Fin h → Fin w → Fin d → Bool`.
- Global 3D pattern counts (`patternCount3D`), the total-vertex identity
  `sum_patternCount3D_eq_total_vertices` justifying empty-type (`q0`) back-calculation, and exact
  Table 2 weighted-sum formulas for 26-connected Euler characteristic, boundary surface area,
  volume, and 3D boundary crease perimeter.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## Shifted-Sum Double-Counting Helpers -/

private theorem sum_fin_succ_right3 {n : ℕ} (f : ℕ → ℚ) (hzero : f n = 0) :
    (∑ i : Fin (n + 1), f i.val) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_castSucc]
  simp [hzero]

private theorem sum_fin_succ_left3 {n : ℕ} (f : ℕ → ℚ) :
    (∑ i : Fin (n + 1), if 0 < i.val then f (i.val - 1) else 0) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_succ]
  simp

/-- Generic 3D half-edge double-counting identity: for any weight `wt : Edge3D → ℚ` over a finset
`S` of in-bounds 3D grid edges, summing the 6 incident half-edge weights (divided by 2) over all
`(h + 1)(w + 1)(d + 1)` grid vertices equals `∑ e ∈ S, wt e`. -/
private theorem sum_halfEdge3D_weight_eq {h w d : ℕ} (S : Finset Edge3D) (wt : Edge3D → ℚ)
    (hbounds : ∀ e ∈ S, match e with
      | .rowEdge i j k => i < h ∧ j < w + 1 ∧ k < d + 1
      | .colEdge i j k => i < h + 1 ∧ j < w ∧ k < d + 1
      | .depthEdge i j k => i < h + 1 ∧ j < w + 1 ∧ k < d) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
      ((if 0 < v.1.val ∧ Edge3D.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val ∈ S then
          wt (.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val) else 0) +
       (if Edge3D.rowEdge v.1.val v.2.1.val v.2.2.val ∈ S then
          wt (.rowEdge v.1.val v.2.1.val v.2.2.val) else 0) +
       (if 0 < v.2.1.val ∧ Edge3D.colEdge v.1.val (v.2.1.val - 1) v.2.2.val ∈ S then
          wt (.colEdge v.1.val (v.2.1.val - 1) v.2.2.val) else 0) +
       (if Edge3D.colEdge v.1.val v.2.1.val v.2.2.val ∈ S then
          wt (.colEdge v.1.val v.2.1.val v.2.2.val) else 0) +
       (if 0 < v.2.2.val ∧ Edge3D.depthEdge v.1.val v.2.1.val (v.2.2.val - 1) ∈ S then
          wt (.depthEdge v.1.val v.2.1.val (v.2.2.val - 1)) else 0) +
       (if Edge3D.depthEdge v.1.val v.2.1.val v.2.2.val ∈ S then
          wt (.depthEdge v.1.val v.2.1.val v.2.2.val) else 0)) / 2) =
      ∑ e ∈ S, wt e := by
  have hR0 :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if 0 < v.1.val ∧ Edge3D.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val ∈ S then
          wt (.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val) else 0) =
      ∑ p : Fin h × Fin (w + 1) × Fin (d + 1),
        if Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.rowEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep := sum_fin_succ_left3 (n := h)
      (fun i ↦ if Edge3D.rowEdge i j.val k.val ∈ S then wt (.rowEdge i j.val k.val) else 0)
    rw [← hstep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < i.val <;> simp [hi]
  have hR1 :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if Edge3D.rowEdge v.1.val v.2.1.val v.2.2.val ∈ S then
          wt (.rowEdge v.1.val v.2.1.val v.2.2.val) else 0) =
      ∑ p : Fin h × Fin (w + 1) × Fin (d + 1),
        if Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.rowEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sum_fin_succ_right3 (n := h)
      (fun i ↦ if Edge3D.rowEdge i j.val k.val ∈ S then wt (.rowEdge i j.val k.val) else 0)
      (by
        have hnot : Edge3D.rowEdge h j.val k.val ∉ S := fun hm ↦ by
          have := hbounds _ hm; omega
        simp [hnot])
  have hC0 :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if 0 < v.2.1.val ∧ Edge3D.colEdge v.1.val (v.2.1.val - 1) v.2.2.val ∈ S then
          wt (.colEdge v.1.val (v.2.1.val - 1) v.2.2.val) else 0) =
      ∑ p : Fin (h + 1) × Fin w × Fin (d + 1),
        if Edge3D.colEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.colEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin w))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep := sum_fin_succ_left3 (n := w)
      (fun j ↦ if Edge3D.colEdge i.val j k.val ∈ S then wt (.colEdge i.val j k.val) else 0)
    rw [← hstep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < j.val <;> simp [hj]
  have hC1 :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if Edge3D.colEdge v.1.val v.2.1.val v.2.2.val ∈ S then
          wt (.colEdge v.1.val v.2.1.val v.2.2.val) else 0) =
      ∑ p : Fin (h + 1) × Fin w × Fin (d + 1),
        if Edge3D.colEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.colEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin w))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sum_fin_succ_right3 (n := w)
      (fun j ↦ if Edge3D.colEdge i.val j k.val ∈ S then wt (.colEdge i.val j k.val) else 0)
      (by
        have hnot : Edge3D.colEdge i.val w k.val ∉ S := fun hm ↦ by
          have := hbounds _ hm; omega
        simp [hnot])
  have hD0 :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if 0 < v.2.2.val ∧ Edge3D.depthEdge v.1.val v.2.1.val (v.2.2.val - 1) ∈ S then
          wt (.depthEdge v.1.val v.2.1.val (v.2.2.val - 1)) else 0) =
      ∑ p : Fin (h + 1) × Fin (w + 1) × Fin d,
        if Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.depthEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep := sum_fin_succ_left3 (n := d)
      (fun k ↦ if Edge3D.depthEdge i.val j.val k ∈ S then wt (.depthEdge i.val j.val k) else 0)
    rw [← hstep]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 < k.val <;> simp [hk]
  have hD1 :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if Edge3D.depthEdge v.1.val v.2.1.val v.2.2.val ∈ S then
          wt (.depthEdge v.1.val v.2.1.val v.2.2.val) else 0) =
      ∑ p : Fin (h + 1) × Fin (w + 1) × Fin d,
        if Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.depthEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact sum_fin_succ_right3 (n := d)
      (fun k ↦ if Edge3D.depthEdge i.val j.val k ∈ S then wt (.depthEdge i.val j.val k) else 0)
      (by
        have hnot : Edge3D.depthEdge i.val j.val d ∉ S := fun hm ↦ by
          have := hbounds _ hm; omega
        simp [hnot])
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hR0, hR1, hC0, hC1, hD0, hD1]
  have hhalf : ∀ a b c : ℚ, (a + a + b + b + c + c) / 2 = a + b + c := fun a b c ↦ by ring
  rw [hhalf]
  let SR : Finset Edge3D :=
    (Finset.univ.filter fun p : Fin h × Fin (w + 1) × Fin (d + 1) ↦
      Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val ∈ S).image
      (fun p ↦ Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val)
  let SC : Finset Edge3D :=
    (Finset.univ.filter fun p : Fin (h + 1) × Fin w × Fin (d + 1) ↦
      Edge3D.colEdge p.1.val p.2.1.val p.2.2.val ∈ S).image
      (fun p ↦ Edge3D.colEdge p.1.val p.2.1.val p.2.2.val)
  let SD : Finset Edge3D :=
    (Finset.univ.filter fun p : Fin (h + 1) × Fin (w + 1) × Fin d ↦
      Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val ∈ S).image
      (fun p ↦ Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val)
  have hS_eq : S = SR ∪ SC ∪ SD := by
    ext e
    simp only [SR, SC, SD, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro he
      have hb := hbounds e he
      cases e with
      | rowEdge i j k => left; left; exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), he, rfl⟩
      | colEdge i j k => left; right; exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), he, rfl⟩
      | depthEdge i j k => right; exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), he, rfl⟩
    · rintro ((⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) | ⟨_, h, rfl⟩) <;> exact h
  have hdRC : Disjoint SR SC := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
  have hdRCD : Disjoint (SR ∪ SC) SD := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
  conv_rhs => rw [hS_eq]
  rw [Finset.sum_union hdRCD, Finset.sum_union hdRC]
  have hSR : ∑ e ∈ SR, wt e =
      ∑ p : Fin h × Fin (w + 1) × Fin (d + 1),
        if Edge3D.rowEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.rowEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ hp; injection hp with h1 h2 h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
    rw [Finset.sum_filter]
  have hSC : ∑ e ∈ SC, wt e =
      ∑ p : Fin (h + 1) × Fin w × Fin (d + 1),
        if Edge3D.colEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.colEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ hp; injection hp with h1 h2 h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
    rw [Finset.sum_filter]
  have hSD : ∑ e ∈ SD, wt e =
      ∑ p : Fin (h + 1) × Fin (w + 1) × Fin d,
        if Edge3D.depthEdge p.1.val p.2.1.val p.2.2.val ∈ S then
          wt (.depthEdge p.1.val p.2.1.val p.2.2.val) else 0 := by
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ hp; injection hp with h1 h2 h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))]
    rw [Finset.sum_filter]
  rw [hSR, hSC, hSD]

/-- Generic 3D quarter-face double-counting identity: summing the 12 incident quarter-face
indicators (divided by 4) over all `(h + 1)(w + 1)(d + 1)` grid vertices equals `S.card`. -/
private theorem sum_quarterFace3D_eq_card {h w d : ℕ} (S : Finset Face3D)
    (hbounds : ∀ f ∈ S, match f with
      | .colDepth i j k => i < h + 1 ∧ j < w ∧ k < d
      | .rowDepth i j k => i < h ∧ j < w + 1 ∧ k < d
      | .rowCol i j k => i < h ∧ j < w ∧ k < d + 1) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
      ((∑ u : Fin 2, ∑ z : Fin 2,
          if (u = 0 → 0 < v.2.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
             Face3D.colDepth v.1.val (v.2.1.val - (1 - u.val)) (v.2.2.val - (1 - z.val)) ∈ S then
            (1 : ℚ) else 0) +
       (∑ u : Fin 2, ∑ z : Fin 2,
          if (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
             Face3D.rowDepth (v.1.val - (1 - u.val)) v.2.1.val (v.2.2.val - (1 - z.val)) ∈ S then
            (1 : ℚ) else 0) +
       (∑ u : Fin 2, ∑ z : Fin 2,
          if (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.1.val) ∧
             Face3D.rowCol (v.1.val - (1 - u.val)) (v.2.1.val - (1 - z.val)) v.2.2.val ∈ S then
            (1 : ℚ) else 0)) / 4) = (S.card : ℚ) := by
  have hshift : ∀ {n : ℕ} (u : Fin 2) (g : ℕ → ℚ), g n = 0 →
      (∑ i : Fin (n + 1), if (u = 0 → 0 < i.val) then g (i.val - (1 - u.val)) else 0) =
        ∑ i : Fin n, g i.val := by
    intro n u g hzero
    fin_cases u
    · simpa using sum_fin_succ_left3 (n := n) g
    · simpa using sum_fin_succ_right3 (n := n) g hzero
  have hCD : ∀ u z : Fin 2,
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if (u = 0 → 0 < v.2.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
           Face3D.colDepth v.1.val (v.2.1.val - (1 - u.val)) (v.2.2.val - (1 - z.val)) ∈ S then
          (1 : ℚ) else 0) =
      ∑ p : Fin (h + 1) × Fin w × Fin d,
        if Face3D.colDepth p.1.val p.2.1.val p.2.2.val ∈ S then (1 : ℚ) else 0 := by
    intro u z
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : ∀ j : Fin (w + 1),
        (∑ k : Fin (d + 1),
          if (u = 0 → 0 < j.val) ∧ (z = 0 → 0 < k.val) ∧
             Face3D.colDepth i.val (j.val - (1 - u.val)) (k.val - (1 - z.val)) ∈ S then
            (1 : ℚ) else 0) =
        if (u = 0 → 0 < j.val) then
          ∑ k : Fin d, if Face3D.colDepth i.val (j.val - (1 - u.val)) k.val ∈ S then (1 : ℚ) else 0
        else 0 := by
      intro j
      by_cases hj : u = 0 → 0 < j.val
      · simp only [eq_true hj, true_and, ↓reduceIte]
        have hstep := hshift (n := d) z
          (fun k ↦ if Face3D.colDepth i.val (j.val - (1 - u.val)) k ∈ S then (1 : ℚ) else 0)
          (by
            have hnot : Face3D.colDepth i.val (j.val - (1 - u.val)) d ∉ S := fun hm ↦ by
              have := hbounds _ hm; omega
            simp only [hnot, ↓reduceIte])
        rw [← hstep]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : z = 0 → 0 < k.val
        · simp only [eq_true hk, true_and, ↓reduceIte]
        · simp only [eq_false hk, false_and, ↓reduceIte]
      · simp only [eq_false hj, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hsplit]
    exact hshift (n := w) u
      (fun j ↦ ∑ k : Fin d, if Face3D.colDepth i.val j k.val ∈ S then (1 : ℚ) else 0)
      (by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : Face3D.colDepth i.val w k.val ∉ S := fun hm ↦ by
          have := hbounds _ hm; omega
        simp only [hnot, ↓reduceIte])
  have hRD : ∀ u z : Fin 2,
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
           Face3D.rowDepth (v.1.val - (1 - u.val)) v.2.1.val (v.2.2.val - (1 - z.val)) ∈ S then
          (1 : ℚ) else 0) =
      ∑ p : Fin h × Fin (w + 1) × Fin d,
        if Face3D.rowDepth p.1.val p.2.1.val p.2.2.val ∈ S then (1 : ℚ) else 0 := by
    intro u z
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin h))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : ∀ i : Fin (h + 1),
        (∑ k : Fin (d + 1),
          if (u = 0 → 0 < i.val) ∧ (z = 0 → 0 < k.val) ∧
             Face3D.rowDepth (i.val - (1 - u.val)) j.val (k.val - (1 - z.val)) ∈ S then
            (1 : ℚ) else 0) =
        if (u = 0 → 0 < i.val) then
          ∑ k : Fin d, if Face3D.rowDepth (i.val - (1 - u.val)) j.val k.val ∈ S then (1 : ℚ) else 0
        else 0 := by
      intro i
      by_cases hi : u = 0 → 0 < i.val
      · simp only [eq_true hi, true_and, ↓reduceIte]
        have hstep := hshift (n := d) z
          (fun k ↦ if Face3D.rowDepth (i.val - (1 - u.val)) j.val k ∈ S then (1 : ℚ) else 0)
          (by
            have hnot : Face3D.rowDepth (i.val - (1 - u.val)) j.val d ∉ S := fun hm ↦ by
              have := hbounds _ hm; omega
            simp only [hnot, ↓reduceIte])
        rw [← hstep]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : z = 0 → 0 < k.val
        · simp only [eq_true hk, true_and, ↓reduceIte]
        · simp only [eq_false hk, false_and, ↓reduceIte]
      · simp only [eq_false hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hsplit]
    exact hshift (n := h) u
      (fun i ↦ ∑ k : Fin d, if Face3D.rowDepth i j.val k.val ∈ S then (1 : ℚ) else 0)
      (by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : Face3D.rowDepth h j.val k.val ∉ S := fun hm ↦ by
          have := hbounds _ hm; omega
        simp only [hnot, ↓reduceIte])
  have hRC : ∀ u z : Fin 2,
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.1.val) ∧
           Face3D.rowCol (v.1.val - (1 - u.val)) (v.2.1.val - (1 - z.val)) v.2.2.val ∈ S then
          (1 : ℚ) else 0) =
      ∑ p : Fin h × Fin w × Fin (d + 1),
        if Face3D.rowCol p.1.val p.2.1.val p.2.2.val ∈ S then (1 : ℚ) else 0 := by
    intro u z
    simp only [Fintype.sum_prod_type]
    have hsplit : ∀ i : Fin (h + 1),
        (∑ j : Fin (w + 1), ∑ k : Fin (d + 1),
          if (u = 0 → 0 < i.val) ∧ (z = 0 → 0 < j.val) ∧
             Face3D.rowCol (i.val - (1 - u.val)) (j.val - (1 - z.val)) k.val ∈ S then
            (1 : ℚ) else 0) =
        if (u = 0 → 0 < i.val) then
          ∑ j : Fin w, ∑ k : Fin (d + 1),
            if Face3D.rowCol (i.val - (1 - u.val)) j.val k.val ∈ S then (1 : ℚ) else 0
        else 0 := by
      intro i
      by_cases hi : u = 0 → 0 < i.val
      · simp only [eq_true hi, true_and, ↓reduceIte]
        have hstep := hshift (n := w) z
          (fun j ↦ ∑ k : Fin (d + 1),
            if Face3D.rowCol (i.val - (1 - u.val)) j k.val ∈ S then (1 : ℚ) else 0)
          (by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hnot : Face3D.rowCol (i.val - (1 - u.val)) w k.val ∉ S := fun hm ↦ by
              have := hbounds _ hm; omega
            simp only [hnot, ↓reduceIte])
        rw [← hstep]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : z = 0 → 0 < j.val
        · simp only [eq_true hj, true_and, ↓reduceIte]
        · simp only [eq_false hj, false_and, ↓reduceIte, Finset.sum_const_zero]
      · simp only [eq_false hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hsplit]
    exact hshift (n := h) u
      (fun i ↦ ∑ j : Fin w, ∑ k : Fin (d + 1),
        if Face3D.rowCol i j.val k.val ∈ S then (1 : ℚ) else 0)
      (by
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : Face3D.rowCol h j.val k.val ∉ S := fun hm ↦ by
          have := hbounds _ hm; omega
        simp [hnot])
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumCD :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        ∑ u : Fin 2, ∑ z : Fin 2,
          if (u = 0 → 0 < v.2.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
             Face3D.colDepth v.1.val (v.2.1.val - (1 - u.val)) (v.2.2.val - (1 - z.val)) ∈ S then
            (1 : ℚ) else 0) =
      4 * ∑ p : Fin (h + 1) × Fin w × Fin d,
        if Face3D.colDepth p.1.val p.2.1.val p.2.2.val ∈ S then (1 : ℚ) else 0 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (h + 1) × Fin (w + 1) × Fin (d + 1))),
      hCD, Fin.sum_univ_two]
    ring
  have hsumRD :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        ∑ u : Fin 2, ∑ z : Fin 2,
          if (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
             Face3D.rowDepth (v.1.val - (1 - u.val)) v.2.1.val (v.2.2.val - (1 - z.val)) ∈ S then
            (1 : ℚ) else 0) =
      4 * ∑ p : Fin h × Fin (w + 1) × Fin d,
        if Face3D.rowDepth p.1.val p.2.1.val p.2.2.val ∈ S then (1 : ℚ) else 0 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (h + 1) × Fin (w + 1) × Fin (d + 1))),
      hRD, Fin.sum_univ_two]
    ring
  have hsumRC :
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        ∑ u : Fin 2, ∑ z : Fin 2,
          if (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.1.val) ∧
             Face3D.rowCol (v.1.val - (1 - u.val)) (v.2.1.val - (1 - z.val)) v.2.2.val ∈ S then
            (1 : ℚ) else 0) =
      4 * ∑ p : Fin h × Fin w × Fin (d + 1),
        if Face3D.rowCol p.1.val p.2.1.val p.2.2.val ∈ S then (1 : ℚ) else 0 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (h + 1) × Fin (w + 1) × Fin (d + 1))),
      hRC, Fin.sum_univ_two]
    ring
  rw [hsumCD, hsumRD, hsumRC]
  have hq : ∀ a b c : ℚ, (4 * a + 4 * b + 4 * c) / 4 = a + b + c := fun a b c ↦ by ring
  rw [hq]
  let SCD : Finset Face3D :=
    (Finset.univ.filter fun p : Fin (h + 1) × Fin w × Fin d ↦
      Face3D.colDepth p.1.val p.2.1.val p.2.2.val ∈ S).image
      (fun p ↦ Face3D.colDepth p.1.val p.2.1.val p.2.2.val)
  let SRD : Finset Face3D :=
    (Finset.univ.filter fun p : Fin h × Fin (w + 1) × Fin d ↦
      Face3D.rowDepth p.1.val p.2.1.val p.2.2.val ∈ S).image
      (fun p ↦ Face3D.rowDepth p.1.val p.2.1.val p.2.2.val)
  let SRC : Finset Face3D :=
    (Finset.univ.filter fun p : Fin h × Fin w × Fin (d + 1) ↦
      Face3D.rowCol p.1.val p.2.1.val p.2.2.val ∈ S).image
      (fun p ↦ Face3D.rowCol p.1.val p.2.1.val p.2.2.val)
  have hS_eq : S = SCD ∪ SRD ∪ SRC := by
    ext f
    simp only [SCD, SRD, SRC, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hf
      have hb := hbounds f hf
      cases f with
      | colDepth i j k => left; left; exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), hf, rfl⟩
      | rowDepth i j k => left; right; exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), hf, rfl⟩
      | rowCol i j k => right; exact ⟨(⟨i, hb.1⟩, ⟨j, hb.2.1⟩, ⟨k, hb.2.2⟩), hf, rfl⟩
    · rintro ((⟨_, h, rfl⟩ | ⟨_, h, rfl⟩) | ⟨_, h, rfl⟩) <;> exact h
  have hd1 : Disjoint SCD SRD := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩; cases hc
  have hd2 : Disjoint (SCD ∪ SRD) SRC := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
    · rcases Finset.mem_image.mp h1 with ⟨_, _, hc⟩; cases hc
  have hcard : S.card = SCD.card + SRD.card + SRC.card := by
    conv_lhs => rw [hS_eq]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [hcard, Nat.cast_add, Nat.cast_add]
  have h1 : SCD.card =
      (Finset.univ.filter fun p : Fin (h + 1) × Fin w × Fin d ↦
        Face3D.colDepth p.1.val p.2.1.val p.2.2.val ∈ S).card :=
    Finset.card_image_of_injective _ (by
      intro p₁ p₂ hp; injection hp with h1 h2 h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
  have h2 : SRD.card =
      (Finset.univ.filter fun p : Fin h × Fin (w + 1) × Fin d ↦
        Face3D.rowDepth p.1.val p.2.1.val p.2.2.val ∈ S).card :=
    Finset.card_image_of_injective _ (by
      intro p₁ p₂ hp; injection hp with h1 h2 h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
  have h3 : SRC.card =
      (Finset.univ.filter fun p : Fin h × Fin w × Fin (d + 1) ↦
        Face3D.rowCol p.1.val p.2.1.val p.2.2.val ∈ S).card :=
    Finset.card_image_of_injective _ (by
      intro p₁ p₂ hp; injection hp with h1 h2 h3
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
  rw [h1, h2, h3]
  simp

private theorem int_sub_one_add_fin2 {n : ℕ} (u : Fin 2) (h : u = 0 → 0 < n) :
    ((n : ℤ) - 1 + (u.val : ℤ)) = ((n - (1 - u.val) : ℕ) : ℤ) := by
  fin_cases u
  · have hpos := h rfl; dsimp; omega
  · dsimp; omega

/-! ## Global Vertex-Sum Identities for $V, E, F, C, \chi$, Surface Area, Volume & Perimeter -/

/-- Summing `localV3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global vertex
count $V$ of `complexOfField3D B`. -/
theorem sum_localV3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localV3D (vertexNeighborhood3D B v)) =
      ((complexOfField3D B).vertices.card : ℚ) := by
  have hV_eq :
      (complexOfField3D B).vertices =
        (Finset.univ.filter fun v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) ↦
          (⟨v.1.val, v.2.1.val, v.2.2.val⟩ : Coord3D) ∈ (complexOfField3D B).vertices).image
          (fun v ↦ ⟨v.1.val, v.2.1.val, v.2.2.val⟩) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      have hb := mem_complexOfField3D_vertices_bounds B hc
      exact ⟨(⟨c.row, hb.1⟩, ⟨c.col, hb.2.1⟩, ⟨c.depth, hb.2.2⟩), hc, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  have hcard :
      (complexOfField3D B).vertices.card =
        (Finset.univ.filter fun v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) ↦
          (⟨v.1.val, v.2.1.val, v.2.2.val⟩ : Coord3D) ∈ (complexOfField3D B).vertices).card := by
    conv_lhs => rw [hV_eq]
    rw [Finset.card_image_of_injective]
    intro v₁ v₂ hv
    have h1 := congrArg Coord3D.row hv
    have h2 := congrArg Coord3D.col hv
    have h3 := congrArg Coord3D.depth hv
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  rw [hcard]
  have hpt : ∀ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
      localV3D (vertexNeighborhood3D B v) =
        if (⟨v.1.val, v.2.1.val, v.2.2.val⟩ : Coord3D) ∈ (complexOfField3D B).vertices then
          1 else 0 := by
    intro v
    rw [localV3D_eq_ite_exists]
    have hiff :
        (∃ x : Fin 3 → Fin 2, (vertexNeighborhood3D B v).cell x = true) ↔
          (⟨v.1.val, v.2.1.val, v.2.2.val⟩ : Coord3D) ∈ (complexOfField3D B).vertices := by
      rw [mem_complexOfField3D_vertices_iff]
      simp only [vertexNeighborhood3D_cell]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x 0, x 1, x 2, hx⟩
      · rintro ⟨di, dj, dk, h⟩
        refine ⟨sliceCorner 0 di dj dk, ?_⟩
        simpa only [sliceCorner_zero_0, sliceCorner_zero_1, sliceCorner_zero_2] using h
    simp only [hiff]
  simp_rw [hpt]
  simp

/-- Summing `localE3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global edge count
$E$ of `complexOfField3D B`. -/
theorem sum_localE3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localE3D (vertexNeighborhood3D B v)) =
      ((complexOfField3D B).edges.card : ℚ) := by
  have hbounds : ∀ e ∈ (complexOfField3D B).edges, match e with
      | .rowEdge i j k => i < h ∧ j < w + 1 ∧ k < d + 1
      | .colEdge i j k => i < h + 1 ∧ j < w ∧ k < d + 1
      | .depthEdge i j k => i < h + 1 ∧ j < w + 1 ∧ k < d := by
    intro e he; cases e <;> exact mem_complexOfField3D_edges_bounds B he
  have hsum := sum_halfEdge3D_weight_eq (complexOfField3D B).edges (fun _ ↦ 1) hbounds
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localE3D_eq_sum_axes]
  simp only [Fin.sum_univ_two, vertexNeighborhood3D_cell, sliceCorner_zero_0, sliceCorner_zero_1,
    sliceCorner_zero_2, sliceCorner_one_0, sliceCorner_one_1, sliceCorner_one_2,
    sliceCorner_two_0, sliceCorner_two_1, sliceCorner_two_2]
  congr 1
  have h00 : ∀ n : ℕ, ((n : ℤ) - 1 + ((0 : Fin 2).val : ℤ)) = (n : ℤ) - 1 := fun n ↦ by simp
  have h01 : ∀ n : ℕ, ((n : ℤ) - 1 + ((1 : Fin 2).val : ℤ)) = (n : ℤ) := fun n ↦ by simp
  simp only [h00, h01]
  have hR0 :
      (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val ||
       sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val) = true ↔
      0 < v.1.val ∧ Edge3D.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val ∈
        (complexOfField3D B).edges := by
    rw [mem_complexOfField3D_edges_iff]
    by_cases hv : 0 < v.1.val
    · have hsub : ((v.1.val - 1 : ℕ) : ℤ) = (v.1.val : ℤ) - 1 := by omega
      simp only [hv, true_and, hsub, Bool.or_eq_true, or_assoc]
    · have hzero : v.1.val = 0 := by omega
      refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 hv⟩
      simp only [hzero, Nat.cast_zero, zero_sub] at h
      simp [sampleField3D_of_out_of_bounds] at h
  have hR1 :
      (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val ||
       sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B v.1.val v.2.1.val v.2.2.val) = true ↔
      Edge3D.rowEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges := by
    rw [mem_complexOfField3D_edges_iff]; simp only [Bool.or_eq_true, or_assoc]
  have hC0 :
      (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val ||
       sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val) = true ↔
      0 < v.2.1.val ∧ Edge3D.colEdge v.1.val (v.2.1.val - 1) v.2.2.val ∈
        (complexOfField3D B).edges := by
    rw [mem_complexOfField3D_edges_iff]
    by_cases hv : 0 < v.2.1.val
    · have hsub : ((v.2.1.val - 1 : ℕ) : ℤ) = (v.2.1.val : ℤ) - 1 := by omega
      simp only [hv, true_and, hsub, Bool.or_eq_true, or_assoc]
    · have hzero : v.2.1.val = 0 := by omega
      refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 hv⟩
      simp only [hzero, Nat.cast_zero, zero_sub] at h
      simp [sampleField3D_of_out_of_bounds] at h
  have hC1 :
      (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val ||
       sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B v.1.val v.2.1.val v.2.2.val) = true ↔
      Edge3D.colEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges := by
    rw [mem_complexOfField3D_edges_iff]; simp only [Bool.or_eq_true, or_assoc]
  have hD0 :
      (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) ||
       sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1)) = true ↔
      0 < v.2.2.val ∧ Edge3D.depthEdge v.1.val v.2.1.val (v.2.2.val - 1) ∈
        (complexOfField3D B).edges := by
    rw [mem_complexOfField3D_edges_iff]
    by_cases hv : 0 < v.2.2.val
    · have hsub : ((v.2.2.val - 1 : ℕ) : ℤ) = (v.2.2.val : ℤ) - 1 := by omega
      simp only [hv, true_and, hsub, Bool.or_eq_true, or_assoc]
    · have hzero : v.2.2.val = 0 := by omega
      refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 hv⟩
      simp only [hzero, Nat.cast_zero, zero_sub] at h
      simp [sampleField3D_of_out_of_bounds] at h
  have hD1 :
      (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val ||
       sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val ||
       sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val ||
       sampleField3D B v.1.val v.2.1.val v.2.2.val) = true ↔
      Edge3D.depthEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges := by
    rw [mem_complexOfField3D_edges_iff]; simp only [Bool.or_eq_true, or_assoc]
  simp only [hR0, hR1, hC0, hC1, hD0, hD1]
  ring

/-- Summing `localPerimeter3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global
3D perimeter (`perimeter3D B`, total boundary dihedral crease length). -/
theorem sum_localPerimeter3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
      localPerimeter3D (vertexNeighborhood3D B v)) = (perimeter3D B : ℚ) := by
  have hbounds : ∀ e ∈ (complexOfField3D B).edges, match e with
      | .rowEdge i j k => i < h ∧ j < w + 1 ∧ k < d + 1
      | .colEdge i j k => i < h + 1 ∧ j < w ∧ k < d + 1
      | .depthEdge i j k => i < h + 1 ∧ j < w + 1 ∧ k < d := by
    intro e he; cases e <;> exact mem_complexOfField3D_edges_bounds B he
  rw [perimeter3D_eq_sum, Nat.cast_sum]
  rw [← sum_halfEdge3D_weight_eq (complexOfField3D B).edges
    (fun e ↦ (edgeCreaseMultiplicity3D B e : ℚ)) hbounds]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localPerimeter3D_eq_sum_axes]
  simp only [Fin.sum_univ_two, vertexNeighborhood3D_cell, sliceCorner_zero_0, sliceCorner_zero_1,
    sliceCorner_zero_2, sliceCorner_one_0, sliceCorner_one_1, sliceCorner_one_2,
    sliceCorner_two_0, sliceCorner_two_1, sliceCorner_two_2]
  congr 1
  have h00 : ∀ n : ℕ, ((n : ℤ) - 1 + ((0 : Fin 2).val : ℤ)) = (n : ℤ) - 1 := fun n ↦ by simp
  have h01 : ∀ n : ℕ, ((n : ℤ) - 1 + ((1 : Fin 2).val : ℤ)) = (n : ℤ) := fun n ↦ by simp
  simp only [h00, h01]
  have hR0 :
      (sliceCreaseMultiplicity
        (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1))
        (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val)
        (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1))
        (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val) : ℚ) =
      if 0 < v.1.val ∧ Edge3D.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val ∈
          (complexOfField3D B).edges then
        (edgeCreaseMultiplicity3D B (.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val) : ℚ) else 0 := by
    by_cases hv : 0 < v.1.val
    · have hsub : ((v.1.val - 1 : ℕ) : ℤ) = (v.1.val : ℤ) - 1 := by omega
      by_cases hm : Edge3D.rowEdge (v.1.val - 1) v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges
      · simp [hv, hm, edgeCreaseMultiplicity3D_rowEdge, hsub]
      · simp only [hv, hm, and_false, ↓reduceIte]
        rw [mem_complexOfField3D_edges_iff] at hm
        simp only [hsub] at hm
        have h1 : sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1)
            ((v.2.2.val : ℤ) - 1) = false := Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inl ht)
        have h2 : sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inl ht))
        have h3 : sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inl ht)))
        have h4 : sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inr ht)))
        rw [h1, h2, h3, h4, sliceCreaseMultiplicity_eq_zero_of_all_false]; norm_num
    · have hzero : v.1.val = 0 := by omega
      simp only [hzero, Nat.cast_zero, zero_sub]
      simp [sampleField3D_of_out_of_bounds, sliceCreaseMultiplicity_eq_zero_of_all_false]
  have hR1 :
      (sliceCreaseMultiplicity
        (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1))
        (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val)
        (sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1))
        (sampleField3D B v.1.val v.2.1.val v.2.2.val) : ℚ) =
      if Edge3D.rowEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges then
        (edgeCreaseMultiplicity3D B (.rowEdge v.1.val v.2.1.val v.2.2.val) : ℚ) else 0 := by
    by_cases hm : Edge3D.rowEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges
    · simp [hm, edgeCreaseMultiplicity3D_rowEdge]
    · simp only [hm, ↓reduceIte]
      rw [mem_complexOfField3D_edges_iff] at hm
      have h1 : sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inl ht)
      have h2 : sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inl ht))
      have h3 : sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inl ht)))
      have h4 : sampleField3D B v.1.val v.2.1.val v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inr ht)))
      rw [h1, h2, h3, h4, sliceCreaseMultiplicity_eq_zero_of_all_false]; norm_num
  have hC0 :
      (sliceCreaseMultiplicity
        (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1))
        (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val)
        (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1))
        (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val) : ℚ) =
      if 0 < v.2.1.val ∧ Edge3D.colEdge v.1.val (v.2.1.val - 1) v.2.2.val ∈
          (complexOfField3D B).edges then
        (edgeCreaseMultiplicity3D B (.colEdge v.1.val (v.2.1.val - 1) v.2.2.val) : ℚ) else 0 := by
    by_cases hv : 0 < v.2.1.val
    · have hsub : ((v.2.1.val - 1 : ℕ) : ℤ) = (v.2.1.val : ℤ) - 1 := by omega
      by_cases hm : Edge3D.colEdge v.1.val (v.2.1.val - 1) v.2.2.val ∈ (complexOfField3D B).edges
      · simp [hv, hm, edgeCreaseMultiplicity3D_colEdge, hsub]
      · simp only [hv, hm, and_false, ↓reduceIte]
        rw [mem_complexOfField3D_edges_iff] at hm
        simp only [hsub] at hm
        have h1 : sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1)
            ((v.2.2.val : ℤ) - 1) = false := Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inl ht)
        have h2 : sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inl ht))
        have h3 : sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inl ht)))
        have h4 : sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inr ht)))
        rw [h1, h2, h3, h4, sliceCreaseMultiplicity_eq_zero_of_all_false]; norm_num
    · have hzero : v.2.1.val = 0 := by omega
      simp only [hzero, Nat.cast_zero, zero_sub]
      simp [sampleField3D_of_out_of_bounds, sliceCreaseMultiplicity_eq_zero_of_all_false]
  have hC1 :
      (sliceCreaseMultiplicity
        (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1))
        (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val)
        (sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1))
        (sampleField3D B v.1.val v.2.1.val v.2.2.val) : ℚ) =
      if Edge3D.colEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges then
        (edgeCreaseMultiplicity3D B (.colEdge v.1.val v.2.1.val v.2.2.val) : ℚ) else 0 := by
    by_cases hm : Edge3D.colEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges
    · simp [hm, edgeCreaseMultiplicity3D_colEdge]
    · simp only [hm, ↓reduceIte]
      rw [mem_complexOfField3D_edges_iff] at hm
      have h1 : sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inl ht)
      have h2 : sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inl ht))
      have h3 : sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inl ht)))
      have h4 : sampleField3D B v.1.val v.2.1.val v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inr ht)))
      rw [h1, h2, h3, h4, sliceCreaseMultiplicity_eq_zero_of_all_false]; norm_num
  have hD0 :
      (sliceCreaseMultiplicity
        (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1))
        (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1))
        (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1))
        (sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1)) : ℚ) =
      if 0 < v.2.2.val ∧ Edge3D.depthEdge v.1.val v.2.1.val (v.2.2.val - 1) ∈
          (complexOfField3D B).edges then
        (edgeCreaseMultiplicity3D B (.depthEdge v.1.val v.2.1.val (v.2.2.val - 1)) : ℚ) else 0 := by
    by_cases hv : 0 < v.2.2.val
    · have hsub : ((v.2.2.val - 1 : ℕ) : ℤ) = (v.2.2.val : ℤ) - 1 := by omega
      by_cases hm : Edge3D.depthEdge v.1.val v.2.1.val (v.2.2.val - 1) ∈ (complexOfField3D B).edges
      · simp [hv, hm, edgeCreaseMultiplicity3D_depthEdge, hsub]
      · simp only [hv, hm, and_false, ↓reduceIte]
        rw [mem_complexOfField3D_edges_iff] at hm
        simp only [hsub] at hm
        have h1 : sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1)
            ((v.2.2.val : ℤ) - 1) = false := Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inl ht)
        have h2 : sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val ((v.2.2.val : ℤ) - 1) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inl ht))
        have h3 : sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) ((v.2.2.val : ℤ) - 1) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inl ht)))
        have h4 : sampleField3D B v.1.val v.2.1.val ((v.2.2.val : ℤ) - 1) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inr ht)))
        rw [h1, h2, h3, h4, sliceCreaseMultiplicity_eq_zero_of_all_false]; norm_num
    · have hzero : v.2.2.val = 0 := by omega
      simp only [hzero, Nat.cast_zero, zero_sub]
      simp [sampleField3D_of_out_of_bounds, sliceCreaseMultiplicity_eq_zero_of_all_false]
  have hD1 :
      (sliceCreaseMultiplicity
        (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val)
        (sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val)
        (sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val)
        (sampleField3D B v.1.val v.2.1.val v.2.2.val) : ℚ) =
      if Edge3D.depthEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges then
        (edgeCreaseMultiplicity3D B (.depthEdge v.1.val v.2.1.val v.2.2.val) : ℚ) else 0 := by
    by_cases hm : Edge3D.depthEdge v.1.val v.2.1.val v.2.2.val ∈ (complexOfField3D B).edges
    · simp [hm, edgeCreaseMultiplicity3D_depthEdge]
    · simp only [hm, ↓reduceIte]
      rw [mem_complexOfField3D_edges_iff] at hm
      have h1 : sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1) v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inl ht)
      have h2 : sampleField3D B ((v.1.val : ℤ) - 1) v.2.1.val v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inl ht))
      have h3 : sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1) v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inl ht)))
      have h4 : sampleField3D B v.1.val v.2.1.val v.2.2.val = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hm (Or.inr (Or.inr (Or.inr ht)))
      rw [h1, h2, h3, h4, sliceCreaseMultiplicity_eq_zero_of_all_false]; norm_num
  rw [hR0, hR1, hC0, hC1, hD0, hD1]
  ring

/-- Summing `localF3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global face count
$F$ of `complexOfField3D B`. -/
theorem sum_localF3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localF3D (vertexNeighborhood3D B v)) =
      ((complexOfField3D B).faces.card : ℚ) := by
  have hbounds : ∀ f ∈ (complexOfField3D B).faces, match f with
      | .colDepth i j k => i < h + 1 ∧ j < w ∧ k < d
      | .rowDepth i j k => i < h ∧ j < w + 1 ∧ k < d
      | .rowCol i j k => i < h ∧ j < w ∧ k < d + 1 := by
    intro f hf; cases f <;> exact mem_complexOfField3D_faces_bounds B hf
  rw [← sum_quarterFace3D_eq_card (complexOfField3D B).faces hbounds]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localF3D_eq_sum_axes]
  congr 1
  have h00 : ∀ n : ℕ, ((n : ℤ) - 1 + ((0 : Fin 2).val : ℤ)) = (n : ℤ) - 1 := fun n ↦ by simp
  have h01 : ∀ n : ℕ, ((n : ℤ) - 1 + ((1 : Fin 2).val : ℤ)) = (n : ℤ) := fun n ↦ by simp
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [vertexNeighborhood3D_cell, sliceCorner_zero_0, sliceCorner_zero_1,
        sliceCorner_zero_2, h00, h01]
      have hiff :
          (sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1 + u.val)
              ((v.2.2.val : ℤ) - 1 + z.val) ||
           sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1 + u.val)
              ((v.2.2.val : ℤ) - 1 + z.val)) = true ↔
          (u = 0 → 0 < v.2.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
            Face3D.colDepth v.1.val (v.2.1.val - (1 - u.val)) (v.2.2.val - (1 - z.val)) ∈
              (complexOfField3D B).faces := by
        by_cases hu : u = 0 → 0 < v.2.1.val
        · by_cases hz : z = 0 → 0 < v.2.2.val
          · rw [int_sub_one_add_fin2 u hu, int_sub_one_add_fin2 z hz,
              mem_complexOfField3D_faces_iff, Bool.or_eq_true]
            exact ⟨fun h ↦ ⟨hu, hz, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
          · have hz0 : z = 0 ∧ v.2.2.val = 0 := by
              fin_cases z
              · exact ⟨rfl, by omega⟩
              · exfalso; exact hz (fun hc ↦ absurd hc (by decide))
            refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ absurd h hz⟩
            simp only [hz0.1, hz0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
            simp [sampleField3D_of_out_of_bounds] at h
        · have hu0 : u = 0 ∧ v.2.1.val = 0 := by
            fin_cases u
            · exact ⟨rfl, by omega⟩
            · exfalso; exact hu (fun hc ↦ absurd hc (by decide))
          refine ⟨fun h ↦ ?_, fun ⟨h, _, _⟩ ↦ absurd h hu⟩
          simp only [hu0.1, hu0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
          simp [sampleField3D_of_out_of_bounds] at h
      simp only [hiff]
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [vertexNeighborhood3D_cell, sliceCorner_one_0, sliceCorner_one_1,
        sliceCorner_one_2, h00, h01]
      have hiff :
          (sampleField3D B ((v.1.val : ℤ) - 1 + u.val) ((v.2.1.val : ℤ) - 1)
              ((v.2.2.val : ℤ) - 1 + z.val) ||
           sampleField3D B ((v.1.val : ℤ) - 1 + u.val) v.2.1.val
              ((v.2.2.val : ℤ) - 1 + z.val)) = true ↔
          (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
            Face3D.rowDepth (v.1.val - (1 - u.val)) v.2.1.val (v.2.2.val - (1 - z.val)) ∈
              (complexOfField3D B).faces := by
        by_cases hu : u = 0 → 0 < v.1.val
        · by_cases hz : z = 0 → 0 < v.2.2.val
          · rw [int_sub_one_add_fin2 u hu, int_sub_one_add_fin2 z hz,
              mem_complexOfField3D_faces_iff, Bool.or_eq_true]
            exact ⟨fun h ↦ ⟨hu, hz, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
          · have hz0 : z = 0 ∧ v.2.2.val = 0 := by
              fin_cases z
              · exact ⟨rfl, by omega⟩
              · exfalso; exact hz (fun hc ↦ absurd hc (by decide))
            refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ absurd h hz⟩
            simp only [hz0.1, hz0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
            simp [sampleField3D_of_out_of_bounds] at h
        · have hu0 : u = 0 ∧ v.1.val = 0 := by
            fin_cases u
            · exact ⟨rfl, by omega⟩
            · exfalso; exact hu (fun hc ↦ absurd hc (by decide))
          refine ⟨fun h ↦ ?_, fun ⟨h, _, _⟩ ↦ absurd h hu⟩
          simp only [hu0.1, hu0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
          simp [sampleField3D_of_out_of_bounds] at h
      simp only [hiff]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [vertexNeighborhood3D_cell, sliceCorner_two_0, sliceCorner_two_1,
      sliceCorner_two_2, h00, h01]
    have hiff :
        (sampleField3D B ((v.1.val : ℤ) - 1 + u.val) ((v.2.1.val : ℤ) - 1 + z.val)
            ((v.2.2.val : ℤ) - 1) ||
         sampleField3D B ((v.1.val : ℤ) - 1 + u.val) ((v.2.1.val : ℤ) - 1 + z.val)
            v.2.2.val) = true ↔
        (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.1.val) ∧
          Face3D.rowCol (v.1.val - (1 - u.val)) (v.2.1.val - (1 - z.val)) v.2.2.val ∈
            (complexOfField3D B).faces := by
      by_cases hu : u = 0 → 0 < v.1.val
      · by_cases hz : z = 0 → 0 < v.2.1.val
        · rw [int_sub_one_add_fin2 u hu, int_sub_one_add_fin2 z hz,
            mem_complexOfField3D_faces_iff, Bool.or_eq_true]
          exact ⟨fun h ↦ ⟨hu, hz, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
        · have hz0 : z = 0 ∧ v.2.1.val = 0 := by
            fin_cases z
            · exact ⟨rfl, by omega⟩
            · exfalso; exact hz (fun hc ↦ absurd hc (by decide))
          refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ absurd h hz⟩
          simp only [hz0.1, hz0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
          simp [sampleField3D_of_out_of_bounds] at h
      · have hu0 : u = 0 ∧ v.1.val = 0 := by
          fin_cases u
          · exact ⟨rfl, by omega⟩
          · exfalso; exact hu (fun hc ↦ absurd hc (by decide))
        refine ⟨fun h ↦ ?_, fun ⟨h, _, _⟩ ↦ absurd h hu⟩
        simp only [hu0.1, hu0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
        simp [sampleField3D_of_out_of_bounds] at h
    simp only [hiff]

/-- Summing `localArea3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global
boundary surface area `surfaceArea3D B`. -/
theorem sum_localArea3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localArea3D (vertexNeighborhood3D B v)) =
      (surfaceArea3D B : ℚ) := by
  have hbounds : ∀ f ∈ boundaryFaces3D B, match f with
      | .colDepth i j k => i < h + 1 ∧ j < w ∧ k < d
      | .rowDepth i j k => i < h ∧ j < w + 1 ∧ k < d
      | .rowCol i j k => i < h ∧ j < w ∧ k < d + 1 := by
    intro f hf
    have hf' : f ∈ (complexOfField3D B).faces := by
      rw [mem_boundaryFaces3D_iff] at hf
      rw [mem_complexOfField3D_faces_iff]
      cases f with
      | colDepth i j k =>
        cases h1 : sampleField3D B ((i : ℤ) - 1) j k <;> cases h2 : sampleField3D B i j k <;>
          simp_all
      | rowDepth i j k =>
        cases h1 : sampleField3D B i ((j : ℤ) - 1) k <;> cases h2 : sampleField3D B i j k <;>
          simp_all
      | rowCol i j k =>
        cases h1 : sampleField3D B i j ((k : ℤ) - 1) <;> cases h2 : sampleField3D B i j k <;>
          simp_all
    cases f <;> exact mem_complexOfField3D_faces_bounds B hf'
  rw [surfaceArea3D_eq_card, ← sum_quarterFace3D_eq_card (boundaryFaces3D B) hbounds]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [localArea3D_eq_sum_axes]
  congr 1
  have h00 : ∀ n : ℕ, ((n : ℤ) - 1 + ((0 : Fin 2).val : ℤ)) = (n : ℤ) - 1 := fun n ↦ by simp
  have h01 : ∀ n : ℕ, ((n : ℤ) - 1 + ((1 : Fin 2).val : ℤ)) = (n : ℤ) := fun n ↦ by simp
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [vertexNeighborhood3D_cell, sliceCorner_zero_0, sliceCorner_zero_1,
        sliceCorner_zero_2, h00, h01]
      have hiff :
          sampleField3D B ((v.1.val : ℤ) - 1) ((v.2.1.val : ℤ) - 1 + u.val)
              ((v.2.2.val : ℤ) - 1 + z.val) ≠
            sampleField3D B v.1.val ((v.2.1.val : ℤ) - 1 + u.val)
              ((v.2.2.val : ℤ) - 1 + z.val) ↔
          (u = 0 → 0 < v.2.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
            Face3D.colDepth v.1.val (v.2.1.val - (1 - u.val)) (v.2.2.val - (1 - z.val)) ∈
              boundaryFaces3D B := by
        by_cases hu : u = 0 → 0 < v.2.1.val
        · by_cases hz : z = 0 → 0 < v.2.2.val
          · rw [int_sub_one_add_fin2 u hu, int_sub_one_add_fin2 z hz, mem_boundaryFaces3D_iff]
            exact ⟨fun h ↦ ⟨hu, hz, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
          · have hz0 : z = 0 ∧ v.2.2.val = 0 := by
              fin_cases z
              · exact ⟨rfl, by omega⟩
              · exfalso; exact hz (fun hc ↦ absurd hc (by decide))
            refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ absurd h hz⟩
            simp only [hz0.1, hz0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
            simp [sampleField3D_of_out_of_bounds] at h
        · have hu0 : u = 0 ∧ v.2.1.val = 0 := by
            fin_cases u
            · exact ⟨rfl, by omega⟩
            · exfalso; exact hu (fun hc ↦ absurd hc (by decide))
          refine ⟨fun h ↦ ?_, fun ⟨h, _, _⟩ ↦ absurd h hu⟩
          simp only [hu0.1, hu0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
          simp [sampleField3D_of_out_of_bounds] at h
      simp only [hiff]
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [vertexNeighborhood3D_cell, sliceCorner_one_0, sliceCorner_one_1,
        sliceCorner_one_2, h00, h01]
      have hiff :
          sampleField3D B ((v.1.val : ℤ) - 1 + u.val) ((v.2.1.val : ℤ) - 1)
              ((v.2.2.val : ℤ) - 1 + z.val) ≠
            sampleField3D B ((v.1.val : ℤ) - 1 + u.val) v.2.1.val
              ((v.2.2.val : ℤ) - 1 + z.val) ↔
          (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.2.val) ∧
            Face3D.rowDepth (v.1.val - (1 - u.val)) v.2.1.val (v.2.2.val - (1 - z.val)) ∈
              boundaryFaces3D B := by
        by_cases hu : u = 0 → 0 < v.1.val
        · by_cases hz : z = 0 → 0 < v.2.2.val
          · rw [int_sub_one_add_fin2 u hu, int_sub_one_add_fin2 z hz, mem_boundaryFaces3D_iff]
            exact ⟨fun h ↦ ⟨hu, hz, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
          · have hz0 : z = 0 ∧ v.2.2.val = 0 := by
              fin_cases z
              · exact ⟨rfl, by omega⟩
              · exfalso; exact hz (fun hc ↦ absurd hc (by decide))
            refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ absurd h hz⟩
            simp only [hz0.1, hz0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
            simp [sampleField3D_of_out_of_bounds] at h
        · have hu0 : u = 0 ∧ v.1.val = 0 := by
            fin_cases u
            · exact ⟨rfl, by omega⟩
            · exfalso; exact hu (fun hc ↦ absurd hc (by decide))
          refine ⟨fun h ↦ ?_, fun ⟨h, _, _⟩ ↦ absurd h hu⟩
          simp only [hu0.1, hu0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
          simp [sampleField3D_of_out_of_bounds] at h
      simp only [hiff]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [vertexNeighborhood3D_cell, sliceCorner_two_0, sliceCorner_two_1,
      sliceCorner_two_2, h00, h01]
    have hiff :
        sampleField3D B ((v.1.val : ℤ) - 1 + u.val) ((v.2.1.val : ℤ) - 1 + z.val)
            ((v.2.2.val : ℤ) - 1) ≠
          sampleField3D B ((v.1.val : ℤ) - 1 + u.val) ((v.2.1.val : ℤ) - 1 + z.val)
            v.2.2.val ↔
        (u = 0 → 0 < v.1.val) ∧ (z = 0 → 0 < v.2.1.val) ∧
          Face3D.rowCol (v.1.val - (1 - u.val)) (v.2.1.val - (1 - z.val)) v.2.2.val ∈
            boundaryFaces3D B := by
      by_cases hu : u = 0 → 0 < v.1.val
      · by_cases hz : z = 0 → 0 < v.2.1.val
        · rw [int_sub_one_add_fin2 u hu, int_sub_one_add_fin2 z hz, mem_boundaryFaces3D_iff]
          exact ⟨fun h ↦ ⟨hu, hz, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
        · have hz0 : z = 0 ∧ v.2.1.val = 0 := by
            fin_cases z
            · exact ⟨rfl, by omega⟩
            · exfalso; exact hz (fun hc ↦ absurd hc (by decide))
          refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ absurd h hz⟩
          simp only [hz0.1, hz0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
          simp [sampleField3D_of_out_of_bounds] at h
      · have hu0 : u = 0 ∧ v.1.val = 0 := by
          fin_cases u
          · exact ⟨rfl, by omega⟩
          · exfalso; exact hu (fun hc ↦ absurd hc (by decide))
        refine ⟨fun h ↦ ?_, fun ⟨h, _, _⟩ ↦ absurd h hu⟩
        simp only [hu0.1, hu0.2, Fin.val_zero, Nat.cast_zero, zero_sub, add_zero] at h
        simp [sampleField3D_of_out_of_bounds] at h
    simp only [hiff]

/-- Summing `localVox3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global active
voxel count `volume3D B`. -/
theorem sum_localVox3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localVox3D (vertexNeighborhood3D B v)) =
      ((complexOfField3D B).voxels.card : ℚ) := by
  have hshift : ∀ {n : ℕ} (u : Fin 2) (g : ℤ → ℚ),
      g (-1) = 0 → g n = 0 →
      (∑ i : Fin (n + 1), g ((i.val : ℤ) - 1 + u.val)) = ∑ i : Fin n, g i.val := by
    intro n u g hm1 hn
    fin_cases u
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, add_zero, hm1, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Nat.cast_one, sub_add_cancel, hn, add_zero]
      rfl
  have hcorner : ∀ x : Fin 3 → Fin 2,
      (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if (vertexNeighborhood3D B v).cell x = true then (1 : ℚ) else 0) =
      ((complexOfField3D B).voxels.card : ℚ) := by
    intro x
    simp only [vertexNeighborhood3D_cell, Fintype.sum_prod_type]
    have h1 :
        (∑ i : Fin (h + 1), ∑ j : Fin (w + 1), ∑ k : Fin (d + 1),
          if sampleField3D B ((i.val : ℤ) - 1 + (x 0).val) ((j.val : ℤ) - 1 + (x 1).val)
              ((k.val : ℤ) - 1 + (x 2).val) = true then (1 : ℚ) else 0) =
        ∑ i : Fin h, ∑ j : Fin w, ∑ k : Fin d,
          if B i j k = true then (1 : ℚ) else 0 := by
      have hk : ∀ (i : ℤ) (j : ℤ),
          (∑ k : Fin (d + 1),
            if sampleField3D B i j ((k.val : ℤ) - 1 + (x 2).val) = true then (1 : ℚ) else 0) =
          ∑ k : Fin d, if sampleField3D B i j k.val = true then (1 : ℚ) else 0 := by
        intro i j
        exact hshift (n := d) (x 2) (fun z ↦ if sampleField3D B i j z = true then (1 : ℚ) else 0)
          (by simp [sampleField3D_of_out_of_bounds])
          (by simp [sampleField3D_of_out_of_bounds])
      simp_rw [hk]
      have hj : ∀ (i : ℤ),
          (∑ j : Fin (w + 1), ∑ k : Fin d,
            if sampleField3D B i ((j.val : ℤ) - 1 + (x 1).val) k.val = true then
              (1 : ℚ) else 0) =
          ∑ j : Fin w, ∑ k : Fin d,
            if sampleField3D B i j.val k.val = true then (1 : ℚ) else 0 := by
        intro i
        exact hshift (n := w) (x 1)
          (fun c ↦ ∑ k : Fin d, if sampleField3D B i c k.val = true then (1 : ℚ) else 0)
          (Finset.sum_eq_zero fun k _ ↦ by simp [sampleField3D_of_out_of_bounds])
          (Finset.sum_eq_zero fun k _ ↦ by simp [sampleField3D_of_out_of_bounds])
      simp_rw [hj]
      have hi := hshift (n := h) (x 0)
        (fun r ↦ ∑ j : Fin w, ∑ k : Fin d,
          if sampleField3D B r j.val k.val = true then (1 : ℚ) else 0)
        (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp [sampleField3D_of_out_of_bounds])
        (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp [sampleField3D_of_out_of_bounds])
      rw [hi]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sampleField3D_of_lt B i.isLt j.isLt k.isLt]
    rw [h1]
    have hV_eq :
        (complexOfField3D B).voxels =
          (Finset.univ.filter fun p : Fin h × Fin w × Fin d ↦ B p.1 p.2.1 p.2.2 = true).image
            (fun p ↦ ⟨p.1.val, p.2.1.val, p.2.2.val⟩) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_complexOfField3D_voxels_iff, sampleField3D_eq_true_iff]
      constructor
      · rintro ⟨a, b, z, ha, hb, hz, hB⟩
        refine ⟨(a, b, z), hB, ?_⟩
        ext <;> dsimp <;> omega
      · rintro ⟨⟨a, b, z⟩, hB, rfl⟩
        exact ⟨a, b, z, rfl, rfl, rfl, hB⟩
    have hcard :
        (complexOfField3D B).voxels.card =
          (Finset.univ.filter fun p : Fin h × Fin w × Fin d ↦ B p.1 p.2.1 p.2.2 = true).card := by
      conv_lhs => rw [hV_eq]
      rw [Finset.card_image_of_injective]
      intro p₁ p₂ hp
      have h1 := congrArg Coord3D.row hp
      have h2 := congrArg Coord3D.col hp
      have h3 := congrArg Coord3D.depth hp
      exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
    rw [hcard]
    have hprod :
        (∑ i : Fin h, ∑ j : Fin w, ∑ k : Fin d, if B i j k = true then (1 : ℚ) else 0) =
        ∑ p : Fin h × Fin w × Fin d, if B p.1 p.2.1 p.2.2 = true then (1 : ℚ) else 0 := by
      simp only [Fintype.sum_prod_type]
    rw [hprod]
    simp
  simp_rw [localVox3D_eq_sum_indicator]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hcorner]
  simp

/-- Summing `localVolume3D` over all `(h + 1)(w + 1)(d + 1)` grid vertices equals `volume3D B`. -/
theorem sum_localVolume3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localVolume3D (vertexNeighborhood3D B v)) =
      (volume3D B : ℚ) := by
  rw [volume3D_eq_voxels_card]
  exact sum_localVox3D_eq B

/-- Main 3D vertex-contribution theorem (26-connected Euler characteristic): summing `localEC3D`
over all `(h + 1)(w + 1)(d + 1)` grid vertices equals the global Euler characteristic
$\chi = V - E + F - C$ of `complexOfField3D B`. -/
theorem sum_localEC3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1), localEC3D (vertexNeighborhood3D B v)) =
      ((complexOfField3D B).eulerChar : ℚ) := by
  simp only [localEC3D_eq_alternating, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_localV3D_eq, sum_localE3D_eq, sum_localF3D_eq, sum_localVox3D_eq,
    CubicalComplex3D.eulerChar_eq]
  push_cast
  ring

/-! ## Pattern Counts and Table 2 Weighted-Sum Formulas -/

/-- Number of grid vertices in a 3D binary field `B` whose $2 \times 2 \times 2$ neighborhood has
symmetry class `p : Pattern3D`. -/
def patternCount3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) (p : Pattern3D) : ℕ :=
  (Finset.univ.filter fun v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1) ↦
    classify3D (vertexNeighborhood3D B v) = p).card

/-- Express `patternCount3D` as a sum of `0/1` indicators over all grid vertices. -/
theorem patternCount3D_eq_sum {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) (p : Pattern3D) :
    patternCount3D B p =
      ∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
        if classify3D (vertexNeighborhood3D B v) = p then 1 else 0 := by
  simp [patternCount3D]

/-- The 22 pattern counts sum to the total number of grid vertices `(h + 1)(w + 1)(d + 1)`,
justifying back-calculation of the empty type `q0` (`main.tex:340`). -/
theorem sum_patternCount3D_eq_total_vertices {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (∑ p : Pattern3D, patternCount3D B p) = (h + 1) * (w + 1) * (d + 1) := by
  simp_rw [patternCount3D_eq_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- Generic reindexing identity: summing `wt (classify3D (vertexNeighborhood3D B v))` over all grid
vertices equals the Table 2 weighted sum over `Pattern3D`. -/
theorem sum_weight_classify3D_eq {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (wt : Pattern3D → ℚ) :
    (∑ v : Fin (h + 1) × Fin (w + 1) × Fin (d + 1),
      wt (classify3D (vertexNeighborhood3D B v))) =
    ∑ p : Pattern3D, (patternCount3D B p : ℚ) * wt p := by
  simp_rw [patternCount3D_eq_sum, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Global 26-connected Euler characteristic equals the Table 2 weighted sum over `Pattern3D`. -/
theorem eulerChar26C_eq_weighted_sum {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    ((complexOfField3D B).eulerChar : ℚ) =
      ∑ p : Pattern3D, (patternCount3D B p : ℚ) * table2EC p := by
  rw [← sum_localEC3D_eq, ← sum_weight_classify3D_eq]
  exact Finset.sum_congr rfl fun v _ ↦ localEC3D_eq_table2 _

/-- Global boundary surface area equals the repaired Table 2 (`table2Area`) weighted sum over
`Pattern3D`. -/
theorem surfaceArea3D_eq_weighted_sum {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (surfaceArea3D B : ℚ) =
      ∑ p : Pattern3D, (patternCount3D B p : ℚ) * table2Area p := by
  rw [← sum_localArea3D_eq, ← sum_weight_classify3D_eq]
  exact Finset.sum_congr rfl fun v _ ↦ localArea3D_eq_table2 _

/-- Global volume equals the Table 2 (`table2Volume`) weighted sum over `Pattern3D`. -/
theorem volume3D_eq_weighted_sum {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (volume3D B : ℚ) =
      ∑ p : Pattern3D, (patternCount3D B p : ℚ) * table2Volume p := by
  rw [← sum_localVolume3D_eq, ← sum_weight_classify3D_eq]
  exact Finset.sum_congr rfl fun v _ ↦ localVolume3D_eq_table2 _

/-- Global 3D perimeter (boundary dihedral crease length) equals the Table 2 (`table2Perimeter`)
weighted sum over `Pattern3D`. -/
theorem perimeter3D_eq_weighted_sum {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    (perimeter3D B : ℚ) =
      ∑ p : Pattern3D, (patternCount3D B p : ℚ) * table2Perimeter p := by
  rw [← sum_localPerimeter3D_eq, ← sum_weight_classify3D_eq]
  exact Finset.sum_congr rfl fun v _ ↦ localPerimeter3D_eq_table2 _

end Papers.arxiv_2311_11740
