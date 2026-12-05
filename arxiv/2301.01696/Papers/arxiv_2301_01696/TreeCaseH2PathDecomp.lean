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

public import Papers.arxiv_2301_01696.TreeCaseH2PathRev
import Papers.arxiv_2301_01696.TreeCaseH2PathDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Unbounded `2`-Paths): Surjectivity, Exact Bijection, and `⊕W[1]`-Hardness

This module completes the unbounded `2`-path subcase of Lemma `lem:TreeHardnessCaseH`
(`arXiv:2301.01696`, Section 4.1, `main.tex:1270–1280`):
1. `twoPath_arc_bridge_decomp`: exact arc-bridge alternating decomposition of the interior path
   `P'` of length `twoPathLen m` in any rainbow copy `S` of `T`.
2. `twoPath_recover_sigma_phi`: recovery of `σ : SingleCycle m` and
   `φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ)) Gc` from the
   decomposed arc sequence.
3. `twoPathForwardMap_surjective` & `twoPathHost_rainbow_card_eq`: `1:1` bijection between
   rainbow copies of `T` in `twoPathHost` and pairs `⟨σ, φ⟩`.
4. `lem_TreeHardnessCaseH_unboundedTwoPaths`: unconditional `⊕W[1]`-hardness of `ParitySub 𝒯`
   for any recursively enumerable class `𝒯` of trees with unbounded `2`-paths.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Arc-Bridge Decomposition of the Interior Path `P'` -/

section ArcBridgeDecomp

/-- Counting lemma: if `E_bridge` has cardinality `2 m^2` and `T12` has cardinality `4 m^2`,
and every bridge edge connects two internal vertices in `T12` forming a matching on simple path
`v`, then every `i ∈ T12` is incident to a bridge edge in `E_bridge`. -/
private theorem twoPath_t12_bridge_of_counts {m L : ℕ} {x : CpHomInstance}
    {u0 uL : {w // w ∈ x.host.vertices}}
    (hcu0 : lookupCol x.host x.colList u0.1 = m * m)
    (hcuL : lookupCol x.host x.colList uL.1 = m * m + 1)
    (v : ℕ → ℕ) (hv0 : v 0 = 4 * u0.1 + 2) (hvL : v L = 4 * uL.1 + 1)
    (hv_inj : ∀ {i j : ℕ}, i ≤ L → j ≤ L → v i = v j → i = j)
    {E_bridge T12 : Finset ℕ}
    (hEb_def : E_bridge = (Finset.range L).filter fun i => ¬(v i % 4 = 3 ∨ v (i + 1) % 4 = 3))
    (hT12_def : T12 = (Finset.range (L + 1)).filter fun i => 0 < i ∧ i < L ∧ v i % 4 ≠ 3)
    (hE_bridge_spec : ∀ i ∈ E_bridge,
      ∃ u ∈ x.host.vertices, lookupCol x.host x.colList u < m * m ∧
        ((v i = 4 * u + 1 ∧ v (i + 1) = 4 * u + 2) ∨
         (v i = 4 * u + 2 ∧ v (i + 1) = 4 * u + 1)))
    (hE_bridge_card : E_bridge.card = 2 * (m * m))
    (hT12_card : T12.card = 4 * (m * m)) :
    ∀ i ∈ T12, i ∈ E_bridge ∨ i - 1 ∈ E_bridge := by
  classical
  let f : ℕ × Bool → ℕ := fun p => if p.2 then p.1 + 1 else p.1
  have hf_maps : Set.MapsTo f (E_bridge ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool))
      (T12 : Set ℕ) := by
    intro p hp
    obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
    have hpL : p.1 < L := Finset.mem_range.mp (Finset.mem_filter.mp (hEb_def ▸ hp1)).1
    obtain ⟨u, _, hcu, hbr | hbr⟩ := hE_bridge_spec p.1 hp1
    · have hp1_ne0 : p.1 ≠ 0 := fun h0 => by rw [h0] at hbr; omega
      have hp1_neL : p.1 + 1 ≠ L := fun hL => by rw [hL] at hbr; omega
      cases hp2 : p.2 <;> simp only [f, hp2, ↓reduceIte, Bool.false_eq_true, Finset.mem_coe,
        hT12_def, Finset.mem_filter, Finset.mem_range]
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
    · have hp1_ne0 : p.1 ≠ 0 := fun h0 => by
        rw [h0, hv0] at hbr
        have : u = u0.1 := by omega
        subst this; omega
      have hp1_neL : p.1 + 1 ≠ L := fun hL => by
        rw [hL, hvL] at hbr
        have : u = uL.1 := by omega
        subst this; omega
      cases hp2 : p.2 <;> simp only [f, hp2, ↓reduceIte, Bool.false_eq_true, Finset.mem_coe,
        hT12_def, Finset.mem_filter, Finset.mem_range]
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
  have hf_inj : Set.InjOn f (E_bridge ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_product.mp hp₁).1
    have h2 := (Finset.mem_product.mp hp₂).1
    have h1L : p₁.1 < L := Finset.mem_range.mp (Finset.mem_filter.mp (hEb_def ▸ h1)).1
    have h2L : p₂.1 < L := Finset.mem_range.mp (Finset.mem_filter.mp (hEb_def ▸ h2)).1
    cases b1 : p₁.2 <;> cases b2 : p₂.2 <;>
      simp only [f, b1, b2, ↓reduceIte, Bool.false_eq_true] at heq
    · exact Prod.ext heq (b1.trans b2.symm)
    · exfalso
      obtain ⟨u₁, _, _, hbr1 | hbr1⟩ := hE_bridge_spec p₁.1 h1 <;>
      obtain ⟨u₂, _, _, hbr2 | hbr2⟩ := hE_bridge_spec p₂.1 h2 <;> rw [heq] at hbr1
      · omega
      · have hu : u₁ = u₂ := by omega
        have hv_eq : v p₂.1 = v (p₂.1 + 1 + 1) := by rw [hbr2.1, hbr1.2, hu]
        have := hv_inj (by omega) (by omega) hv_eq; omega
      · have hu : u₁ = u₂ := by omega
        have hv_eq : v p₂.1 = v (p₂.1 + 1 + 1) := by rw [hbr2.1, hbr1.2, hu]
        have := hv_inj (by omega) (by omega) hv_eq; omega
      · omega
    · exfalso
      obtain ⟨u₁, _, _, hbr1 | hbr1⟩ := hE_bridge_spec p₁.1 h1 <;>
      obtain ⟨u₂, _, _, hbr2 | hbr2⟩ := hE_bridge_spec p₂.1 h2 <;> rw [← heq] at hbr2
      · omega
      · have hu : u₁ = u₂ := by omega
        have hv_eq : v p₁.1 = v (p₁.1 + 1 + 1) := by rw [hbr1.1, hbr2.2, hu]
        have := hv_inj (by omega) (by omega) hv_eq; omega
      · have hu : u₁ = u₂ := by omega
        have hv_eq : v p₁.1 = v (p₁.1 + 1 + 1) := by rw [hbr1.1, hbr2.2, hu]
        have := hv_inj (by omega) (by omega) hv_eq; omega
      · omega
    · exact Prod.ext (by omega) (b1.trans b2.symm)
  have himg_eq : (E_bridge ×ˢ (Finset.univ : Finset Bool)).image f = T12 := by
    refine Finset.eq_of_subset_of_card_le
      (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        exact hf_maps hp)
      (by
        rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_univ,
          Fintype.card_bool, hE_bridge_card, hT12_card]; omega)
  intro i hi
  rw [← himg_eq, Finset.mem_image] at hi
  obtain ⟨⟨k, b⟩, hk, hkb⟩ := hi
  have hkE := (Finset.mem_product.mp hk).1
  cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true] at hkb
  · left; rwa [← hkb]
  · right; have : k = i - 1 := by omega
    rwa [← this]

/-- **Part 3a-i of Surjectivity (helper)**: Counting arc/bridge steps on the interior path `P'`
shows every internal non-tag-3 vertex is incident to a bridge edge, every bridge step has colour
`< m^2`, and every arc in `splitTorusArcs m` appears on `P'`. -/
private theorem twoPath_arc_bridge_counts {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    {x : CpHomInstance}
    (S : (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced.Subgraph)
    (hRain : (twoPathHost (((k, m), (T, path)), x)).2.IsRainbow S)
    {u0 uL : {w // w ∈ x.host.vertices}}
    {hw0 : 4 * u0.1 + 2 ∈ (twoPathHost (((k, m), (T, path)), x)).2.toGraph.vertices}
    {hwL : 4 * uL.1 + 1 ∈ (twoPathHost (((k, m), (T, path)), x)).2.toGraph.vertices}
    {h0S : ⟨4 * u0.1 + 2, hw0⟩ ∈ S.verts}
    {hLS : ⟨4 * uL.1 + 1, hwL⟩ ∈ S.verts}
    (P' : S.coe.Walk ⟨⟨4 * u0.1 + 2, hw0⟩, h0S⟩ ⟨⟨4 * uL.1 + 1, hwL⟩, hLS⟩)
    (hcu0 : lookupCol x.host x.colList u0.1 = m * m)
    (hcuL : lookupCol x.host x.colList uL.1 = m * m + 1)
    (hP'path : P'.IsPath)
    (hP'len : P'.length = twoPathLen m)
    (hV1_iff : ∀ w : S.verts, w.1.1 % 4 ≠ 0 ↔ w ∈ P'.support) :
    (∀ a ∈ splitTorusArcs m, ∃ idx < (validArcInsts m x).length,
      (∃ i ≤ twoPathLen m, (P'.getVert i).1.1 = 4 * (idx * (twoPathSubdivLen m - 1)) + 3) ∧
      (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
       lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) = a) ∧
    (∀ i < twoPathLen m,
      ¬((P'.getVert i).1.1 % 4 = 3 ∨ (P'.getVert (i + 1)).1.1 % 4 = 3) →
      ∃ u ∈ x.host.vertices, lookupCol x.host x.colList u < m * m ∧
        (((P'.getVert i).1.1 = 4 * u + 1 ∧ (P'.getVert (i + 1)).1.1 = 4 * u + 2) ∨
         ((P'.getVert i).1.1 = 4 * u + 2 ∧ (P'.getVert (i + 1)).1.1 = 4 * u + 1))) ∧
    (∀ i, 0 < i → i < twoPathLen m → (P'.getVert i).1.1 % 4 ≠ 3 →
      ¬((P'.getVert i).1.1 % 4 = 3 ∨ (P'.getVert (i + 1)).1.1 % 4 = 3) ∨
      ¬((P'.getVert (i - 1)).1.1 % 4 = 3 ∨ (P'.getVert i).1.1 % 4 = 3)) := by
  classical
  let H := (twoPathHost (((k, m), (T, path)), x)).2
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have hM_def : twoPathSubdivLen m = 2 * (m * m) + 2 := rfl
  have hL_eq : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
    simp only [twoPathLen_def]; ring
  have hL_val : twoPathLen m = (2 * (m * m) + 1) * twoPathSubdivLen m + 2 * (m * m) := rfl
  let v (i : ℕ) : ℕ := (P'.getVert i).1.1
  have hv0 : v 0 = 4 * u0.1 + 2 := by simp [v]
  have hvL : v (twoPathLen m) = 4 * uL.1 + 1 := by
    simp only [v, ← hP'len, SimpleGraph.Walk.getVert_length]
  have hv_inj : ∀ {i j : ℕ}, i ≤ twoPathLen m → j ≤ twoPathLen m → v i = v j → i = j := by
    intro i j hi hj heq
    exact walk_getVert_inj_of_isPath hP'path (by omega) (by omega)
      (Subtype.ext (Subtype.ext heq))
  have hv_mod : ∀ i ≤ twoPathLen m, v i % 4 ≠ 0 := fun i _ =>
    (hV1_iff (P'.getVert i)).mpr (SimpleGraph.Walk.getVert_mem_support P' i)
  have hv_adj : ∀ i < twoPathLen m, H.toGraph.toSimpleGraph.Adj (v i) (v (i + 1)) := fun i hi =>
    S.adj_sub (walk_adj_getVert_succ P' (by omega))
  -- Decode any tag-3 vertex on `P'` into `(idx, t)`.
  have htag3_decode : ∀ i ≤ twoPathLen m, v i % 4 = 3 →
      ∃ idx < (validArcInsts m x).length, ∃ t < twoPathSubdivLen m - 1,
        v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3 := by
    intro i _ hmod
    have hw := twoPathHost_mem_verts_iff.mp (P'.getVert i).1.2
    dsimp only [v] at hmod ⊢
    rcases hw with ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨r, hr, heq⟩
    · omega
    · omega
    · omega
    · refine ⟨r / (twoPathSubdivLen m - 1), Nat.div_lt_of_lt_mul (by rwa [mul_comm]),
        r % (twoPathSubdivLen m - 1), Nat.mod_lt _ (by omega), ?_⟩
      rw [heq]; congr 1; congr 1; rw [Nat.mul_comm, Nat.div_add_mod]
  -- Neighbours of any tag-3 vertex on `P'` are `{arcPrev, arcNext}` in `P'`.
  have htag3_on_P'_nbrs : ∀ {i idx t : ℕ}, i ≤ twoPathLen m →
      idx < (validArcInsts m x).length → t < twoPathSubdivLen m - 1 →
      v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3 →
      0 < i ∧ i < twoPathLen m ∧
      ((v (i - 1) = (if t = 0 then 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3) ∧
        v (i + 1) = (if t =
          twoPathSubdivLen m - 2 then 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3)) ∨
       (v (i - 1) = (if t =
         twoPathSubdivLen m - 2 then 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3) ∧
        v (i + 1) = (if t = 0 then 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3))) := by
    intro i idx t hi hidx ht hvi
    have hi0 : 0 < i := by
      by_contra h0; have : i = 0 := by omega
      subst this; omega
    have hiL : i < twoPathLen m := by
      by_contra hL; have : i = twoPathLen m := by omega
      subst this; omega
    have hprev_adj : H.toGraph.toSimpleGraph.Adj (v i) (v (i - 1)) := by
      have h := hv_adj (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h; exact h.symm
    have hnext_adj : H.toGraph.toSimpleGraph.Adj (v i) (v (i + 1)) := hv_adj i hiL
    rw [hvi, twoPathHost_tag3_adj_iff hm hidx ht] at hprev_adj hnext_adj
    have hne : v (i - 1) ≠ v (i + 1) := fun h => by
      have := hv_inj (by omega) (by omega) h; omega
    refine ⟨hi0, hiL, ?_⟩
    rcases hprev_adj with hp1 | hp2 <;> rcases hnext_adj with hn1 | hn2
    · exact absurd (hp1.trans hn1.symm) hne
    · exact Or.inl ⟨hp1, hn2⟩
    · exact Or.inr ⟨hp2, hn1⟩
    · exact absurd (hp2.trans hn2.symm) hne
  -- An arc `idx` has ONE tag-3 vertex on `P'` iff it has ALL `M - 1` tag-3 vertices on `P'`.
  let I_S : Finset ℕ := (Finset.range (validArcInsts m x).length).filter fun idx =>
    ∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1)) + 3
  have harc_step_up : ∀ {idx t : ℕ}, idx < (validArcInsts m x).length →
      t + 1 < twoPathSubdivLen m - 1 →
      (∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3) →
      (∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3) := by
    rintro idx t hidx ht ⟨i, hi, hvi⟩
    obtain ⟨hi0, hiL, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := htag3_on_P'_nbrs hi hidx (by omega) hvi
    · simp only [show ¬(t = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h2
      exact ⟨i + 1, by omega, h2⟩
    · simp only [show ¬(t = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h1
      exact ⟨i - 1, by omega, h1⟩
  have harc_step_down : ∀ {idx t : ℕ}, idx < (validArcInsts m x).length →
      0 < t → t < twoPathSubdivLen m - 1 →
      (∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3) →
      (∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3) := by
    rintro idx t hidx ht0 ht ⟨i, hi, hvi⟩
    obtain ⟨hi0, hiL, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := htag3_on_P'_nbrs hi hidx ht hvi
    · simp only [show ¬(t = 0) by omega, ↓reduceIte] at h1
      exact ⟨i - 1, by omega, h1⟩
    · simp only [show ¬(t = 0) by omega, ↓reduceIte] at h2
      exact ⟨i + 1, by omega, h2⟩
  have harc_all_of_mem : ∀ idx ∈ I_S, ∀ t < twoPathSubdivLen m - 1,
      ∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3 := by
    intro idx hidx t ht
    obtain ⟨hidx_lt, h0⟩ := Finset.mem_filter.mp hidx
    rw [Finset.mem_range] at hidx_lt
    induction t with
    | zero => simpa using h0
    | succ t ih => exact harc_step_up hidx_lt ht (ih (by omega))
  have harc_mem_of_any : ∀ {idx t : ℕ}, idx < (validArcInsts m x).length →
      t < twoPathSubdivLen m - 1 →
      (∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3) →
      idx ∈ I_S := by
    intro idx t hidx ht hex
    induction t with
    | zero =>
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, ?_⟩
      simpa using hex
    | succ t ih =>
      exact ih (by omega) (by simpa using harc_step_down hidx (by omega) ht hex)
  -- Rainbow colours `nInt + 2 .. nInt + 2 + 2*m^2` give `2 * m^2 + 1 ≤ I_S.card`.
  set eInt := T.edgeList.filter fun p =>
    decide (p.1 ∉ twoPathInterior m path ∧ p.2 ∉ twoPathInterior m path)
  set nInt := eInt.length
  have hnumC : H.numColors = nInt + 2 + (splitTorusArcs m).length := rfl
  have hI_S_has_arc : ∀ a ∈ splitTorusArcs m, ∃ idx ∈ I_S,
      (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
       lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) = a := by
    intro a ha
    obtain ⟨aIdx, haIdx, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨p, q, hadj, hcol⟩ := hRain ⟨nInt + 2 + aIdx, by rw [hnumC]; omega⟩
    rw [twoPathHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨j, hj, hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨idx, hidx, hc, ⟨hp, hq⟩ | ⟨hq, hp⟩⟩
    · change nInt + 2 + aIdx = j at hc; change j < nInt at hj; omega
    · change nInt + 2 + aIdx = nInt at hc; omega
    · change nInt + 2 + aIdx = nInt + 1 at hc; omega
    · have hqS : q ∈ S.verts := S.edge_vert hadj.symm
      have hqP : ⟨q, hqS⟩ ∈ P'.support := (hV1_iff ⟨q, hqS⟩).mp (by dsimp; omega)
      obtain ⟨i, hi, hiq⟩ := (mem_support_iff_exists_getVert P' ⟨q, hqS⟩).mp hqP
      have hidx_in : idx ∈ I_S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hidx, ⟨i, by omega, by simp [v, hiq, hq]⟩⟩
      have hinst_mem : (validArcInsts m x).getD idx (0, 0) ∈ validArcInsts m x := by
        rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
      have ha_mem : (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
          lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) ∈
          splitTorusArcs m := ((mem_validArcInsts_iff _ _).mp hinst_mem).2.2.2
      change nInt + 2 + aIdx = nInt + 2 + _ at hc
      have hidxOf_eq : (splitTorusArcs m).idxOf
          (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
           lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) = aIdx := by omega
      have ha_eq : (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
          lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) =
          (splitTorusArcs m)[aIdx]'haIdx := by
        have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha_mem)
        have hget' : (splitTorusArcs m)[aIdx]'haIdx =
            (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
             lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) := by
          rw [← hget]; congr 1; exact hidxOf_eq.symm
        exact hget'.symm
      exact ⟨idx, hidx_in, ha_eq⟩
    · have hpS : p ∈ S.verts := S.edge_vert hadj
      have hpP : ⟨p, hpS⟩ ∈ P'.support := (hV1_iff ⟨p, hpS⟩).mp (by dsimp; omega)
      obtain ⟨i, hi, hip⟩ := (mem_support_iff_exists_getVert P' ⟨p, hpS⟩).mp hpP
      have hidx_in : idx ∈ I_S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hidx, ⟨i, by omega, by simp [v, hip, hp]⟩⟩
      have hinst_mem : (validArcInsts m x).getD idx (0, 0) ∈ validArcInsts m x := by
        rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
      have ha_mem : (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
          lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) ∈
          splitTorusArcs m := ((mem_validArcInsts_iff _ _).mp hinst_mem).2.2.2
      change nInt + 2 + aIdx = nInt + 2 + _ at hc
      have hidxOf_eq : (splitTorusArcs m).idxOf
          (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
           lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) = aIdx := by omega
      have ha_eq : (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
          lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) =
          (splitTorusArcs m)[aIdx]'haIdx := by
        have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha_mem)
        have hget' : (splitTorusArcs m)[aIdx]'haIdx =
            (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
             lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) := by
          rw [← hget]; congr 1; exact hidxOf_eq.symm
        exact hget'.symm
      exact ⟨idx, hidx_in, ha_eq⟩
  have hI_S_ge : 2 * (m * m) + 1 ≤ I_S.card := by
    have hlen : (splitTorusArcs m).length = 2 * (m * m) + 1 := splitTorusArcs_length (by omega)
    calc 2 * (m * m) + 1 = (Finset.range (splitTorusArcs m).length).card := by
          rw [Finset.card_range, hlen]
      _ ≤ I_S.card := by
        refine Finset.card_le_card_of_injOn
          (fun aIdx => if h : aIdx < (splitTorusArcs m).length then
            (hI_S_has_arc ((splitTorusArcs m)[aIdx]'h) (List.getElem_mem h)).choose else 0)
          (fun aIdx ha => by
            simp only [Finset.mem_coe, Finset.mem_range] at ha
            simp only [ha, ↓reduceDIte]
            exact (hI_S_has_arc _ (List.getElem_mem ha)).choose_spec.1)
          (fun a₁ ha₁ a₂ ha₂ heq => by
            simp only [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
            simp only [ha₁, ha₂, ↓reduceDIte] at heq
            have h1 := (hI_S_has_arc _ (List.getElem_mem ha₁)).choose_spec.2
            have h2 := (hI_S_has_arc _ (List.getElem_mem ha₂)).choose_spec.2
            rw [heq] at h1
            exact (splitTorusArcs_nodup hm).getElem_inj_iff.mp (h1.symm.trans h2))
  -- Partition `Finset.range (twoPathLen m)` into arc steps `E_arc` and bridge steps `E_bridge`.
  let E_arc : Finset ℕ := (Finset.range (twoPathLen m)).filter fun i =>
    v i % 4 = 3 ∨ v (i + 1) % 4 = 3
  let E_bridge : Finset ℕ := (Finset.range (twoPathLen m)).filter fun i =>
    ¬(v i % 4 = 3 ∨ v (i + 1) % 4 = 3)
  have hE_split : E_arc.card + E_bridge.card = twoPathLen m := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (twoPathLen m))
      (p := fun i => v i % 4 = 3 ∨ v (i + 1) % 4 = 3)
    simpa [E_arc, E_bridge] using this
  -- Every `i ∈ E_bridge` is a bridge edge `{4 * u + 1, 4 * u + 2}` with `lookupCol u < m^2`.
  have hE_bridge_spec : ∀ i ∈ E_bridge,
      ∃ u ∈ x.host.vertices, lookupCol x.host x.colList u < m * m ∧
        ((v i = 4 * u + 1 ∧ v (i + 1) = 4 * u + 2) ∨
         (v i = 4 * u + 2 ∧ v (i + 1) = 4 * u + 1)) := by
    intro i hi
    obtain ⟨hiL, hnot3⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hiL
    have hm1 := hv_mod i (by omega)
    have hm2 := hv_mod (i + 1) (by omega)
    obtain ⟨_, hmem | hmem⟩ := hv_adj i hiL
    · change (v i, v (i + 1)) ∈ H.toGraph.edges at hmem
      rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨u, hu, hlt, h1, h2⟩ | ⟨_, _, ⟨_, _, h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h2⟩
      · exact ⟨u, hu, hlt, Or.inl ⟨h1, h2⟩⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · change (v (i + 1), v i) ∈ H.toGraph.edges at hmem
      rw [twoPathHost_mem_edges_iff] at hmem
      rcases hmem with ⟨u, hu, hlt, h2, h1⟩ | ⟨_, _, ⟨_, _, h2, _⟩ | ⟨h2, _⟩⟩ |
          ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h1⟩
      · exact ⟨u, hu, hlt, Or.inr ⟨h1, h2⟩⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  -- Lower bound `I_S.card * twoPathSubdivLen m ≤ E_arc.card` by injecting `I_S × Fin M → E_arc`.
  have hE_arc_ge : I_S.card * twoPathSubdivLen m ≤ E_arc.card := by
    -- For each `(idx, j)` with `idx ∈ I_S` and `j < M`, find the step `i ∈ E_arc` realizing the
    -- `j`-th edge of arc `idx`.
    have hex_edge : ∀ idx ∈ I_S, ∀ j < twoPathSubdivLen m, ∃ i ∈ E_arc,
        if j = 0 then
          (v i = 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2 ∧
            v (i + 1) = 4 * (idx * (twoPathSubdivLen m - 1)) + 3) ∨
          (v (i + 1) = 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2 ∧
            v i = 4 * (idx * (twoPathSubdivLen m - 1)) + 3)
        else if j = twoPathSubdivLen m - 1 then
          (v i = 4 * (idx * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2)) + 3 ∧
            v (i + 1) = 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1) ∨
          (v (i + 1) = 4 * (idx * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2)) + 3 ∧
            v i = 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1)
        else
          (v i = 4 * (idx * (twoPathSubdivLen m - 1) + (j - 1)) + 3 ∧
            v (i + 1) = 4 * (idx * (twoPathSubdivLen m - 1) + j) + 3) ∨
          (v (i + 1) = 4 * (idx * (twoPathSubdivLen m - 1) + (j - 1)) + 3 ∧
            v i = 4 * (idx * (twoPathSubdivLen m - 1) + j) + 3) := by
      intro idx hidx j hj
      have hidx_lt : idx < (validArcInsts m x).length :=
        Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨i, hi, hvi⟩ := harc_all_of_mem idx hidx 0 (by omega)
        obtain ⟨hi0, hiL, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := htag3_on_P'_nbrs hi hidx_lt (by omega) hvi
        · simp only [↓reduceIte] at h1
          refine ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            Or.inr (by rw [show i - 1 + 1 = i by omega, hvi]; omega)⟩, ?_⟩
          simp only [↓reduceIte]; left
          refine ⟨h1, by rw [show i - 1 + 1 = i by omega, hvi]; simp⟩
        · simp only [↓reduceIte] at h2
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL,
            Or.inl (by rw [hvi]; omega)⟩, ?_⟩
          simp only [↓reduceIte]; right
          exact ⟨h2, by simpa using hvi⟩
      · by_cases hjM : j = twoPathSubdivLen m - 1
        · subst hjM
          obtain ⟨i, hi, hvi⟩ := harc_all_of_mem idx hidx (twoPathSubdivLen m - 2) (by omega)
          obtain ⟨hi0, hiL, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := htag3_on_P'_nbrs hi hidx_lt (by omega) hvi
          · simp only [↓reduceIte] at h2
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL,
              Or.inl (by rw [hvi]; omega)⟩, ?_⟩
            simp only [hj0, ↓reduceIte]; left; exact ⟨hvi, h2⟩
          · simp only [↓reduceIte] at h1
            refine ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              Or.inr (by rw [show i - 1 + 1 = i by omega, hvi]; omega)⟩, ?_⟩
            simp only [hj0, ↓reduceIte]; right
            exact ⟨by rw [show i - 1 + 1 = i by omega]; exact hvi, h1⟩
        · obtain ⟨i, hi, hvi⟩ := harc_all_of_mem idx hidx (j - 1) (by omega)
          obtain ⟨hi0, hiL, ⟨_, h2⟩ | ⟨h1, _⟩⟩ := htag3_on_P'_nbrs hi hidx_lt (by omega) hvi
          · simp only [show ¬(j - 1 = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h2
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL,
              Or.inl (by rw [hvi]; omega)⟩, ?_⟩
            simp only [hj0, hjM, ↓reduceIte]; left
            refine ⟨hvi, ?_⟩
            rw [h2]; congr 2; omega
          · simp only [show ¬(j - 1 = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h1
            refine ⟨i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              Or.inr (by rw [show i - 1 + 1 = i by omega, hvi]; omega)⟩, ?_⟩
            simp only [hj0, hjM, ↓reduceIte]; right
            refine ⟨by rw [show i - 1 + 1 = i by omega]; exact hvi, ?_⟩
            rw [h1]; congr 2; omega
    calc I_S.card * twoPathSubdivLen m = (I_S ×ˢ Finset.range (twoPathSubdivLen m)).card := by
          rw [Finset.card_product, Finset.card_range]
      _ ≤ E_arc.card := by
        refine Finset.card_le_card_of_injOn
          (fun p => if h : p.1 ∈ I_S ∧ p.2 < twoPathSubdivLen m then
            (hex_edge p.1 h.1 p.2 h.2).choose else 0)
          (fun p hp => by
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            rw [Finset.mem_range] at h2
            simp only [h1, h2, and_self, ↓reduceDIte]
            exact (hex_edge p.1 h1 p.2 h2).choose_spec.1)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            obtain ⟨h11, h12⟩ := Finset.mem_product.mp hp₁
            obtain ⟨h21, h22⟩ := Finset.mem_product.mp hp₂
            rw [Finset.mem_range] at h12 h22
            simp only [h11, h12, h21, h22, and_self, ↓reduceDIte] at heq
            have hs1 := (hex_edge p₁.1 h11 p₁.2 h12).choose_spec.2
            have hs2 := (hex_edge p₂.1 h21 p₂.2 h22).choose_spec.2
            rw [heq] at hs1
            ext
            · -- First coordinates (`idx`) must match via tag-3 decomposition.
              split_ifs at hs1 <;> split_ifs at hs2
              · rcases hs1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hs2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                try omega
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + 0 =
                      p₂.1 * (twoPathSubdivLen m - 1) + 0)).1
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + 0 =
                      p₂.1 * (twoPathSubdivLen m - 1) + 0)).1
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hs2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
                try omega
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2) =
                      p₂.1 * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2))).1
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2) =
                      p₂.1 * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2))).1
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases hs2 with ⟨h2, _⟩ | ⟨_, h2⟩
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (p₁.2 - 1) =
                      p₂.1 * (twoPathSubdivLen m - 1) + (p₂.2 - 1))).1
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (p₁.2 - 1) =
                      p₂.1 * (twoPathSubdivLen m - 1) + p₂.2)).1
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + p₁.2 =
                      p₂.1 * (twoPathSubdivLen m - 1) + (p₂.2 - 1))).1
                · exact (pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + p₁.2 =
                      p₂.1 * (twoPathSubdivLen m - 1) + p₂.2)).1
            · -- Second coordinates (`j`) must match.
              split_ifs at hs1 <;> split_ifs at hs2
              · omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              · rcases hs1 with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;> rcases hs2 with ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
                · have hp := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (p₁.2 - 1) =
                      p₂.1 * (twoPathSubdivLen m - 1) + (p₂.2 - 1))
                  omega
                · have hpa := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (p₁.2 - 1) =
                      p₂.1 * (twoPathSubdivLen m - 1) + p₂.2)
                  have hpb := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + p₁.2 =
                      p₂.1 * (twoPathSubdivLen m - 1) + (p₂.2 - 1))
                  omega
                · have hpa := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + p₁.2 =
                      p₂.1 * (twoPathSubdivLen m - 1) + (p₂.2 - 1))
                  have hpb := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + (p₁.2 - 1) =
                      p₂.1 * (twoPathSubdivLen m - 1) + p₂.2)
                  omega
                · have hp := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
                    (by omega : p₁.1 * (twoPathSubdivLen m - 1) + p₁.2 =
                      p₂.1 * (twoPathSubdivLen m - 1) + p₂.2)
                  omega)
  -- Exact arc count `I_S.card = 2 * m^2 + 1` and exact bridge count `E_bridge.card ≤ 2 * m^2`.
  have hI_S_card : I_S.card = 2 * (m * m) + 1 := by
    have hle : I_S.card * twoPathSubdivLen m ≤ twoPathLen m :=
      hE_arc_ge.trans (by omega)
    have hlt : I_S.card < 2 * (m * m) + 2 := by nlinarith
    omega
  -- Count tag-3 vertices on `P'`: `T3.card = (2 * m^2 + 1) * (M - 1)`.
  let T3 : Finset ℕ := (Finset.range (twoPathLen m + 1)).filter fun i => v i % 4 = 3
  let T12 : Finset ℕ := (Finset.range (twoPathLen m + 1)).filter fun i =>
    0 < i ∧ i < twoPathLen m ∧ v i % 4 ≠ 3
  have hT3_card : T3.card = (2 * (m * m) + 1) * (twoPathSubdivLen m - 1) := by
    rw [← hI_S_card, ← Finset.card_range (twoPathSubdivLen m - 1), ← Finset.card_product]
    refine (Finset.card_bij
      (fun (p : ℕ × ℕ) (hp : p ∈ I_S ×ˢ Finset.range (twoPathSubdivLen m - 1)) =>
        (harc_all_of_mem p.1 (Finset.mem_product.mp hp).1 p.2
          (Finset.mem_range.mp (Finset.mem_product.mp hp).2)).choose)
      (fun p hp => by
        have hspec := (harc_all_of_mem p.1 (Finset.mem_product.mp hp).1 p.2
          (Finset.mem_range.mp (Finset.mem_product.mp hp).2)).choose_spec
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hs1 := (harc_all_of_mem p₁.1 (Finset.mem_product.mp hp₁).1 p₁.2
          (Finset.mem_range.mp (Finset.mem_product.mp hp₁).2)).choose_spec
        have hs2 := (harc_all_of_mem p₂.1 (Finset.mem_product.mp hp₂).1 p₂.2
          (Finset.mem_range.mp (Finset.mem_product.mp hp₂).2)).choose_spec
        rw [heq] at hs1
        have h12 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
        have h22 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
        have hp := pair_coord_inj (k := twoPathSubdivLen m - 1) h12 h22
          (by omega : p₁.1 * (twoPathSubdivLen m - 1) + p₁.2 =
            p₂.1 * (twoPathSubdivLen m - 1) + p₂.2)
        exact Prod.ext hp.1 hp.2)
      (fun i hi => by
        obtain ⟨hiR, hmod⟩ := Finset.mem_filter.mp hi
        rw [Finset.mem_range] at hiR
        obtain ⟨idx, hidx, t, ht, hvi⟩ := htag3_decode i (by omega) hmod
        have hidx_in : idx ∈ I_S := harc_mem_of_any hidx ht ⟨i, by omega, hvi⟩
        refine ⟨(idx, t), Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr ht⟩, ?_⟩
        have hs := (harc_all_of_mem idx hidx_in t ht).choose_spec
        exact hv_inj hs.1 (by omega) (hs.2.trans hvi.symm))).symm
  have hT12_card : T12.card = 4 * (m * m) := by
    let Tnon3 := (Finset.range (twoPathLen m + 1)).filter fun i => v i % 4 ≠ 3
    have hsplit : T3.card + Tnon3.card = twoPathLen m + 1 := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (twoPathLen m + 1))
        (p := fun i => v i % 4 = 3)
      simpa [T3, Tnon3] using this
    have hTnon3_eq : Tnon3 = insert 0 (insert (twoPathLen m) T12) := by
      ext i
      simp only [Tnon3, T12, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hne⟩
        by_cases h0 : i = 0
        · exact Or.inl h0
        · by_cases hL : i = twoPathLen m
          · exact Or.inr (Or.inl hL)
          · exact Or.inr (Or.inr ⟨hi, by omega, by omega, hne⟩)
      · rintro (rfl | rfl | ⟨hi, _, _, hne⟩)
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
        · exact ⟨hi, hne⟩
    have h0_not : 0 ∉ insert (twoPathLen m) T12 := by
      simp only [T12, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
    have hL_not : twoPathLen m ∉ T12 := by
      simp only [T12, Finset.mem_filter, Finset.mem_range]; omega
    have hTnon3_card : Tnon3.card = T12.card + 2 := by
      rw [hTnon3_eq, Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem hL_not]
    have hcalc : (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) =
        (2 * (m * m) + 1) * (twoPathSubdivLen m - 1) + 4 * (m * m) + 2 := by
      have : twoPathSubdivLen m + 1 = (twoPathSubdivLen m - 1) + 2 := by omega
      rw [this]; ring
    omega
  have hE_arc_le : E_arc.card ≤ I_S.card * twoPathSubdivLen m := by
    have hmap_ex : ∀ i ∈ E_arc, ∃ p ∈ I_S ×ˢ Finset.range (twoPathSubdivLen m),
        (p.2 = 0 ∧
          ((v i = 4 * ((validArcInsts m x).getD p.1 (0, 0)).1 + 2 ∧
            v (i + 1) = 4 * (p.1 * (twoPathSubdivLen m - 1)) + 3) ∨
           (v (i + 1) = 4 * ((validArcInsts m x).getD p.1 (0, 0)).1 + 2 ∧
            v i = 4 * (p.1 * (twoPathSubdivLen m - 1)) + 3))) ∨
        (p.2 = twoPathSubdivLen m - 1 ∧
          ((v i = 4 * (p.1 * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2)) + 3 ∧
            v (i + 1) = 4 * ((validArcInsts m x).getD p.1 (0, 0)).2 + 1) ∨
           (v (i + 1) = 4 * (p.1 * (twoPathSubdivLen m - 1) + (twoPathSubdivLen m - 2)) + 3 ∧
            v i = 4 * ((validArcInsts m x).getD p.1 (0, 0)).2 + 1))) ∨
        (0 < p.2 ∧ p.2 < twoPathSubdivLen m - 1 ∧
          ((v i = 4 * (p.1 * (twoPathSubdivLen m - 1) + (p.2 - 1)) + 3 ∧
            v (i + 1) = 4 * (p.1 * (twoPathSubdivLen m - 1) + p.2) + 3) ∨
           (v (i + 1) = 4 * (p.1 * (twoPathSubdivLen m - 1) + (p.2 - 1)) + 3 ∧
            v i = 4 * (p.1 * (twoPathSubdivLen m - 1) + p.2) + 3))) := by
      intro i hi
      obtain ⟨hiL, h3⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hiL
      obtain ⟨_, hmem | hmem⟩ := hv_adj i hiL
      · change (v i, v (i + 1)) ∈ H.toGraph.edges at hmem
        rw [twoPathHost_mem_edges_iff] at hmem
        rcases hmem with ⟨_, _, _, h1, h2⟩ |
            ⟨idx, hidx, ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
            ⟨idx, hidx, h1, h2⟩
        · omega
        · have hidx_in := harc_mem_of_any hidx (by omega) ⟨i, by omega, h1⟩
          refine ⟨(idx, t + 1), Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr (by omega)⟩,
            Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨by simpa using h1, h2⟩⟩)⟩
        · have hidx_in := harc_mem_of_any hidx (by omega) ⟨i, by omega, h1⟩
          refine ⟨(idx, twoPathSubdivLen m - 1),
            Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr (by omega)⟩,
            Or.inr (Or.inl ⟨rfl, Or.inl ⟨h1, h2⟩⟩)⟩
        · omega
        · omega
        · omega
        · have hidx_in := harc_mem_of_any (t := 0) hidx (by omega)
            ⟨i + 1, by omega, by simpa using h2⟩
          refine ⟨(idx, 0), Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr (by omega)⟩,
            Or.inl ⟨rfl, Or.inl ⟨h1, h2⟩⟩⟩
      · change (v (i + 1), v i) ∈ H.toGraph.edges at hmem
        rw [twoPathHost_mem_edges_iff] at hmem
        rcases hmem with ⟨_, _, _, h2, h1⟩ |
            ⟨idx, hidx, ⟨t, ht, h2, h1⟩ | ⟨h2, h1⟩⟩ |
            ⟨_, _, _, _, h2, h1⟩ | ⟨_, _, _, h2, h1⟩ | ⟨_, _, _, h2, h1⟩ |
            ⟨idx, hidx, h2, h1⟩
        · omega
        · have hidx_in := harc_mem_of_any hidx (by omega) ⟨i + 1, by omega, h2⟩
          refine ⟨(idx, t + 1), Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr (by omega)⟩,
            Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨by simpa using h2, h1⟩⟩)⟩
        · have hidx_in := harc_mem_of_any hidx (by omega) ⟨i + 1, by omega, h2⟩
          refine ⟨(idx, twoPathSubdivLen m - 1),
            Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr (by omega)⟩,
            Or.inr (Or.inl ⟨rfl, Or.inr ⟨h2, h1⟩⟩)⟩
        · omega
        · omega
        · omega
        · have hidx_in := harc_mem_of_any (t := 0) hidx (by omega)
            ⟨i, by omega, by simpa using h1⟩
          refine ⟨(idx, 0), Finset.mem_product.mpr ⟨hidx_in, Finset.mem_range.mpr (by omega)⟩,
            Or.inl ⟨rfl, Or.inr ⟨h2, h1⟩⟩⟩
    calc E_arc.card ≤ (I_S ×ˢ Finset.range (twoPathSubdivLen m)).card := by
          refine Finset.card_le_card_of_injOn
            (fun i => if hi : i ∈ E_arc then (hmap_ex i hi).choose else (0, 0))
            (fun i hi => by
              rw [Finset.mem_coe] at hi ⊢
              simp only [hi, ↓reduceDIte]
              exact (hmap_ex i hi).choose_spec.1)
            (fun i₁ hi₁ i₂ hi₂ heq => by
              rw [Finset.mem_coe] at hi₁ hi₂
              simp only [hi₁, hi₂, ↓reduceDIte] at heq
              have hs1 := (hmap_ex i₁ hi₁).choose_spec.2
              have hs2 := (hmap_ex i₂ hi₂).choose_spec.2
              rw [heq] at hs1
              have hi1L := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
              have hi2L := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
              set p2 := (hmap_ex i₂ hi₂).choose.2
              have hne0M : (0 : ℕ) ≠ twoPathSubdivLen m - 1 := by omega
              have hmatch : ∀ {x y : ℕ},
                  ((v i₁ = x ∧ v (i₁ + 1) = y) ∨ (v (i₁ + 1) = x ∧ v i₁ = y)) →
                  ((v i₂ = x ∧ v (i₂ + 1) = y) ∨ (v (i₂ + 1) = x ∧ v i₂ = y)) →
                  (v i₁ = v i₂ ∧ v (i₁ + 1) = v (i₂ + 1)) ∨
                  (v i₁ = v (i₂ + 1) ∧ v (i₁ + 1) = v i₂) := by
                rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
                · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
                · exact Or.inr ⟨h1.trans h3.symm, h2.trans h4.symm⟩
                · exact Or.inr ⟨h2.trans h4.symm, h1.trans h3.symm⟩
                · exact Or.inl ⟨h2.trans h4.symm, h1.trans h3.symm⟩
              have hsame : (v i₁ = v i₂ ∧ v (i₁ + 1) = v (i₂ + 1)) ∨
                  (v i₁ = v (i₂ + 1) ∧ v (i₁ + 1) = v i₂) := by
                rcases hs1 with ⟨h0, ha⟩ | ⟨hM1, ha⟩ | ⟨ht0, htM, ha⟩
                · rcases hs2 with ⟨_, hb⟩ | ⟨hM1', _⟩ | ⟨ht0', _, _⟩
                  · exact hmatch ha hb
                  · exact absurd (h0.symm.trans hM1') hne0M
                  · exact absurd h0 (Nat.ne_of_gt ht0')
                · rcases hs2 with ⟨h0', _⟩ | ⟨_, hb⟩ | ⟨_, htM', _⟩
                  · exact absurd (h0'.symm.trans hM1) hne0M
                  · exact hmatch ha hb
                  · exact absurd hM1 (Nat.ne_of_lt htM')
                · rcases hs2 with ⟨h0', _⟩ | ⟨hM1', _⟩ | ⟨_, _, hb⟩
                  · exact absurd h0' (Nat.ne_of_gt ht0)
                  · exact absurd hM1' (Nat.ne_of_lt htM)
                  · exact hmatch ha hb
              rcases hsame with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact hv_inj (Nat.le_of_lt hi1L) (Nat.le_of_lt hi2L) h1
              · have e1 := hv_inj (Nat.le_of_lt hi1L) (Nat.succ_le_of_lt hi2L) h1
                have e2 := hv_inj (Nat.succ_le_of_lt hi1L) (Nat.le_of_lt hi2L) h2
                exact absurd e1 (by omega))
      _ = I_S.card * twoPathSubdivLen m := by rw [Finset.card_product, Finset.card_range]
  have hE_bridge_card : E_bridge.card = 2 * (m * m) := by
    have hEar : E_arc.card = (2 * (m * m) + 1) * twoPathSubdivLen m := by
      rw [hI_S_card] at hE_arc_ge hE_arc_le; omega
    omega
  have hT12_bridge : ∀ i ∈ T12, i ∈ E_bridge ∨ i - 1 ∈ E_bridge :=
    twoPath_t12_bridge_of_counts hcu0 hcuL v hv0 hvL hv_inj rfl rfl
      hE_bridge_spec hE_bridge_card hT12_card
  refine ⟨fun a ha => ?_, fun i hi hn => ?_, fun i hi0 hiL hne => ?_⟩
  · obtain ⟨idx, hidx, hcol⟩ := hI_S_has_arc a ha
    obtain ⟨hidx_lt, h0⟩ := Finset.mem_filter.mp hidx
    exact ⟨idx, Finset.mem_range.mp hidx_lt, h0, hcol⟩
  · exact hE_bridge_spec i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hn⟩)
  · rcases hT12_bridge i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hi0, hiL, hne⟩) with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · have h' := (Finset.mem_filter.mp h).2
      rw [show i - 1 + 1 = i by omega] at h'
      exact Or.inr h'

/-- **Part 3a of Surjectivity**: From the interior path `P'` of length `twoPathLen m` produced by
`twoPath_rainbow_structure`, recover the alternating sequence of `2 m^2 + 2` host vertices
`u : Fin (2 * m^2 + 2) → {w // w ∈ x.host.vertices}` and `2 m^2 + 1` arc indices
`idxAt : Fin (2 * m^2 + 1) → ℕ`. -/
theorem twoPath_arc_bridge_decomp {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    {x : CpHomInstance}
    (S : (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced.Subgraph)
    (hRain : (twoPathHost (((k, m), (T, path)), x)).2.IsRainbow S)
    {u0 uL : {w // w ∈ x.host.vertices}}
    {hw0 : 4 * u0.1 + 2 ∈ (twoPathHost (((k, m), (T, path)), x)).2.toGraph.vertices}
    {hwL : 4 * uL.1 + 1 ∈ (twoPathHost (((k, m), (T, path)), x)).2.toGraph.vertices}
    {h0S : ⟨4 * u0.1 + 2, hw0⟩ ∈ S.verts}
    {hLS : ⟨4 * uL.1 + 1, hwL⟩ ∈ S.verts}
    (P' : S.coe.Walk ⟨⟨4 * u0.1 + 2, hw0⟩, h0S⟩ ⟨⟨4 * uL.1 + 1, hwL⟩, hLS⟩)
    (hcu0 : lookupCol x.host x.colList u0.1 = m * m)
    (hcuL : lookupCol x.host x.colList uL.1 = m * m + 1)
    (hP'path : P'.IsPath)
    (hP'len : P'.length = twoPathLen m)
    (hV1_iff : ∀ w : S.verts, w.1.1 % 4 ≠ 0 ↔ w ∈ P'.support) :
    ∃ (u : Fin (2 * (m * m) + 2) → {w // w ∈ x.host.vertices})
      (idxAt : Fin (2 * (m * m) + 1) → ℕ),
      u ⟨0, by omega⟩ = u0 ∧
      u ⟨2 * (m * m) + 1, by omega⟩ = uL ∧
      (∀ r : Fin (2 * (m * m) + 1),
        idxAt r < (validArcInsts m x).length ∧
        (validArcInsts m x).getD (idxAt r) (0, 0) = ((u r.castSucc).1, (u r.succ).1) ∧
        (P'.getVert (r.1 * (twoPathSubdivLen m + 1))).1.1 = 4 * (u r.castSucc).1 + 2 ∧
        (∀ t < twoPathSubdivLen m - 1,
          (P'.getVert (r.1 * (twoPathSubdivLen m + 1) + 1 + t)).1.1 =
            4 * (idxAt r * (twoPathSubdivLen m - 1) + t) + 3) ∧
        (P'.getVert (r.1 * (twoPathSubdivLen m + 1) + twoPathSubdivLen m)).1.1 =
          4 * (u r.succ).1 + 1) ∧
      Function.Injective u ∧
      (∀ a ∈ splitTorusArcs m, ∃ r : Fin (2 * (m * m) + 1),
        (lookupCol x.host x.colList (u r.castSucc).1,
         lookupCol x.host x.colList (u r.succ).1) = a) := by
  classical
  let H := (twoPathHost (((k, m), (T, path)), x)).2
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have hL_eq : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
    simp only [twoPathLen_def]; ring
  let v (i : ℕ) : ℕ := (P'.getVert i).1.1
  have hv0 : v 0 = 4 * u0.1 + 2 := by simp [v]
  have hvL : v (twoPathLen m) = 4 * uL.1 + 1 := by
    simp only [v, ← hP'len, SimpleGraph.Walk.getVert_length]
  have hv_inj : ∀ {i j : ℕ}, i ≤ twoPathLen m → j ≤ twoPathLen m → v i = v j → i = j := by
    intro i j hi hj heq
    exact walk_getVert_inj_of_isPath hP'path (by omega) (by omega)
      (Subtype.ext (Subtype.ext heq))
  have hv_mod : ∀ i ≤ twoPathLen m, v i % 4 ≠ 0 := fun i _ =>
    (hV1_iff (P'.getVert i)).mpr (SimpleGraph.Walk.getVert_mem_support P' i)
  have hv_adj : ∀ i < twoPathLen m, H.toGraph.toSimpleGraph.Adj (v i) (v (i + 1)) := fun i hi =>
    S.adj_sub (walk_adj_getVert_succ P' (by omega))
  obtain ⟨hI_S_has_arc_raw, hE_bridge_raw, hT12_bridge_raw⟩ :=
    twoPath_arc_bridge_counts hm S hRain P' hcu0 hcuL hP'path hP'len hV1_iff
  let I_S : Finset ℕ := (Finset.range (validArcInsts m x).length).filter fun idx =>
    ∃ i ≤ twoPathLen m, v i = 4 * (idx * (twoPathSubdivLen m - 1)) + 3
  let E_arc : Finset ℕ := (Finset.range (twoPathLen m)).filter fun i =>
    v i % 4 = 3 ∨ v (i + 1) % 4 = 3
  let E_bridge : Finset ℕ := (Finset.range (twoPathLen m)).filter fun i =>
    ¬(v i % 4 = 3 ∨ v (i + 1) % 4 = 3)
  let T12 : Finset ℕ := (Finset.range (twoPathLen m + 1)).filter fun i =>
    0 < i ∧ i < twoPathLen m ∧ v i % 4 ≠ 3
  have hI_S_has_arc : ∀ a ∈ splitTorusArcs m, ∃ idx ∈ I_S,
      (lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).1,
       lookupCol x.host x.colList ((validArcInsts m x).getD idx (0, 0)).2) = a := by
    intro a ha
    obtain ⟨idx, hidx, h0, hcol⟩ := hI_S_has_arc_raw a ha
    exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, h0⟩, hcol⟩
  have hE_bridge_spec : ∀ i ∈ E_bridge,
      ∃ u ∈ x.host.vertices, lookupCol x.host x.colList u < m * m ∧
        ((v i = 4 * u + 1 ∧ v (i + 1) = 4 * u + 2) ∨
         (v i = 4 * u + 2 ∧ v (i + 1) = 4 * u + 1)) := fun i hi => by
    obtain ⟨hiL, hnot⟩ := Finset.mem_filter.mp hi
    exact hE_bridge_raw i (Finset.mem_range.mp hiL) hnot
  have hT12_bridge : ∀ i ∈ T12, i ∈ E_bridge ∨ i - 1 ∈ E_bridge := fun i hi => by
    obtain ⟨_, hi0, hiL, hne⟩ := Finset.mem_filter.mp hi
    rcases hT12_bridge_raw i hi0 hiL hne with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, h⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
      rw [show i - 1 + 1 = i by omega]
      exact h
  have htag3_on_P'_nbrs : ∀ {i idx t : ℕ}, i ≤ twoPathLen m →
      idx < (validArcInsts m x).length → t < twoPathSubdivLen m - 1 →
      v i = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3 →
      0 < i ∧ i < twoPathLen m ∧
      ((v (i - 1) = (if t = 0 then 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3) ∧
        v (i + 1) = (if t = twoPathSubdivLen m - 2 then
             4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3)) ∨
       (v (i - 1) = (if t = twoPathSubdivLen m - 2 then
             4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t + 1)) + 3) ∧
        v (i + 1) = (if t = 0 then 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2
           else 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3))) := by
    intro i idx t hi hidx ht hvi
    have hi0 : 0 < i := by
      by_contra h0; have hi_eq : i = 0 := by omega
      rw [hi_eq, hv0] at hvi; omega
    have hiL : i < twoPathLen m := by
      by_contra hL; have hi_eq : i = twoPathLen m := by omega
      rw [hi_eq, hvL] at hvi; omega
    have hprev_adj : H.toGraph.toSimpleGraph.Adj (v i) (v (i - 1)) := by
      have h := hv_adj (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h; exact h.symm
    have hnext_adj : H.toGraph.toSimpleGraph.Adj (v i) (v (i + 1)) := hv_adj i hiL
    rw [hvi, twoPathHost_tag3_adj_iff hm hidx ht] at hprev_adj hnext_adj
    have hne : v (i - 1) ≠ v (i + 1) := fun h => by
      have := hv_inj (by omega) (by omega) h; omega
    refine ⟨hi0, hiL, ?_⟩
    rcases hprev_adj with hp1 | hp2 <;> rcases hnext_adj with hn1 | hn2
    · exact absurd (hp1.trans hn1.symm) hne
    · exact Or.inl ⟨hp1, hn2⟩
    · exact Or.inr ⟨hp2, hn1⟩
    · exact absurd (hp2.trans hn2.symm) hne
  -- Forward propagation along an arc starting from `(v p = 4 * e.1 + 2, v (p + 1) = z_0(idx))`.
  have hfwd_arc : ∀ {p idx : ℕ}, p + twoPathSubdivLen m ≤ twoPathLen m →
      idx < (validArcInsts m x).length →
      v p = 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2 →
      v (p + 1) = 4 * (idx * (twoPathSubdivLen m - 1)) + 3 →
      (∀ t < twoPathSubdivLen m - 1,
        v (p + 1 + t) = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3) ∧
      v (p + twoPathSubdivLen m) = 4 * ((validArcInsts m x).getD idx (0, 0)).2 + 1 := by
    intro p idx hpL hidx hvp hvp1
    have hmid : ∀ t < twoPathSubdivLen m - 1,
        v (p + 1 + t) = 4 * (idx * (twoPathSubdivLen m - 1) + t) + 3 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        cases t with
        | zero => simpa using hvp1
        | succ t =>
          have hcur := ih t (by omega) (by omega)
          obtain ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
            htag3_on_P'_nbrs (i := p + 1 + t) (by omega) hidx (by omega) hcur
          · simp only [show ¬(t = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h2
            simpa [Nat.add_assoc] using h2
          · exfalso
            have hprev : v (p + 1 + t - 1) =
                (if t = 0 then 4 * ((validArcInsts m x).getD idx (0, 0)).1 + 2
                 else 4 * (idx * (twoPathSubdivLen m - 1) + (t - 1)) + 3) := by
              cases t with
              | zero => simpa using hvp
              | succ t' =>
                have h' := ih t' (by omega) (by omega)
                rw [show p + 1 + (t' + 1) - 1 = p + 1 + t' by omega]
                simpa using h'
            rw [hprev] at h1
            by_cases ht0 : t = 0
            · subst ht0
              simp only [show ¬(0 = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h1
              omega
            · simp only [ht0, show ¬(t = twoPathSubdivLen m - 2) by omega, ↓reduceIte] at h1
              omega
    refine ⟨hmid, ?_⟩
    have hlast := hmid (twoPathSubdivLen m - 2) (by omega)
    obtain ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ :=
      htag3_on_P'_nbrs (i := p + 1 + (twoPathSubdivLen m - 2)) (by omega) hidx (by omega) hlast
    · simp only [↓reduceIte] at h2
      rwa [show p + 1 + (twoPathSubdivLen m - 2) + 1 = p + twoPathSubdivLen m by omega] at h2
    · exfalso
      have hprev := hmid (twoPathSubdivLen m - 3) (by omega)
      have hidx_eq : p + 1 + (twoPathSubdivLen m - 2) - 1 = p + 1 + (twoPathSubdivLen m - 3) := by
        omega
      rw [hidx_eq, hprev] at h1
      simp only [↓reduceIte] at h1
      omega
  -- Inductive arc-bridge alternation for every `r ≤ 2 * m^2`.
  have hstep_r : ∀ r (hr : r ≤ 2 * (m * m)),
      ∃ (u_r : {w // w ∈ x.host.vertices}) (idx_r : ℕ) (u_next : {w // w ∈ x.host.vertices}),
        idx_r < (validArcInsts m x).length ∧
        (validArcInsts m x).getD idx_r (0, 0) = (u_r.1, u_next.1) ∧
        v (r * (twoPathSubdivLen m + 1)) = 4 * u_r.1 + 2 ∧
        (∀ t < twoPathSubdivLen m - 1,
          v (r * (twoPathSubdivLen m + 1) + 1 + t) =
            4 * (idx_r * (twoPathSubdivLen m - 1) + t) + 3) ∧
        v (r * (twoPathSubdivLen m + 1) + twoPathSubdivLen m) = 4 * u_next.1 + 1 ∧
        (r < 2 * (m * m) →
          v ((r + 1) * (twoPathSubdivLen m + 1)) = 4 * u_next.1 + 2 ∧
          lookupCol x.host x.colList u_next.1 < m * m) := by
    -- Helper: from `p = r * (M + 1)` with `v p = 4 * u_start + 2` and `p ∉ E_bridge`,
    -- prove one full arc + (if `r < 2 * m^2`) bridge step!
    have hone : ∀ (r : ℕ) (hr : r ≤ 2 * (m * m)) (u_s : {w // w ∈ x.host.vertices}),
        v (r * (twoPathSubdivLen m + 1)) = 4 * u_s.1 + 2 →
        r * (twoPathSubdivLen m + 1) ∉ E_bridge →
        ∃ (idx_r : ℕ) (u_n : {w // w ∈ x.host.vertices}),
          idx_r < (validArcInsts m x).length ∧
          (validArcInsts m x).getD idx_r (0, 0) = (u_s.1, u_n.1) ∧
          (∀ t < twoPathSubdivLen m - 1,
            v (r * (twoPathSubdivLen m + 1) + 1 + t) =
              4 * (idx_r * (twoPathSubdivLen m - 1) + t) + 3) ∧
          v (r * (twoPathSubdivLen m + 1) + twoPathSubdivLen m) = 4 * u_n.1 + 1 ∧
          (r < 2 * (m * m) →
            v ((r + 1) * (twoPathSubdivLen m + 1)) = 4 * u_n.1 + 2 ∧
            lookupCol x.host x.colList u_n.1 < m * m) := by
      intro r hr u_s hvs hnotbr
      set p := r * (twoPathSubdivLen m + 1)
      have hpL : p + twoPathSubdivLen m ≤ twoPathLen m := by
        have : (r + 1) * (twoPathSubdivLen m + 1) ≤ (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have : p + twoPathSubdivLen m + 1 = (r + 1) * (twoPathSubdivLen m + 1) := by
          dsimp only [p]; ring
        omega
      have hp_arc : p ∈ E_arc := by
        by_contra hna
        exact hnotbr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          fun h3 => hna (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩)⟩)
      -- Edge `(v p, v (p + 1))` has `v p % 4 = 2`, so `v (p + 1)` must be `z_0(idx)` with `e.1 =
      -- u_s`.
      have hstep0 : ∃ idx < (validArcInsts m x).length,
          ((validArcInsts m x).getD idx (0, 0)).1 = u_s.1 ∧
          v (p + 1) = 4 * (idx * (twoPathSubdivLen m - 1)) + 3 := by
        obtain ⟨_, hmem | hmem⟩ := hv_adj p (by omega)
        · change (v p, v (p + 1)) ∈ H.toGraph.edges at hmem
          rw [twoPathHost_mem_edges_iff] at hmem
          rcases hmem with ⟨_, _, _, h1, _⟩ | ⟨_, _, ⟨_, _, h1, _⟩ | ⟨h1, _⟩⟩ |
              ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨idx, hidx, h1, h2⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact ⟨idx, hidx, by omega, h2⟩
        · change (v (p + 1), v p) ∈ H.toGraph.edges at hmem
          rw [twoPathHost_mem_edges_iff] at hmem
          rcases hmem with ⟨_, _, _, h2, h1⟩ | ⟨_, _, ⟨_, _, _, h1⟩ | ⟨_, h1⟩⟩ |
              ⟨_, _, _, _, _, h1⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, h1⟩
          · exfalso
            have hp3 := (Finset.mem_filter.mp hp_arc).2
            omega
          · omega
          · omega
          · omega
          · exfalso; have := hv_mod (p + 1) (by omega); omega
          · omega
          · omega
      obtain ⟨idx, hidx, he1, hvp1⟩ := hstep0
      have hinst_mem : (validArcInsts m x).getD idx (0, 0) ∈ validArcInsts m x := by
        rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
      have hu_n_mem : ((validArcInsts m x).getD idx (0, 0)).2 ∈ x.host.vertices :=
        ((mem_validArcInsts_iff _ _).mp hinst_mem).2.1
      let u_n : {w // w ∈ x.host.vertices} := ⟨((validArcInsts m x).getD idx (0, 0)).2, hu_n_mem⟩
      have hfwd := hfwd_arc hpL hidx (by rw [hvs, he1]) hvp1
      refine ⟨idx, u_n, hidx, Prod.ext he1 rfl, hfwd.1, hfwd.2, fun hrlt => ?_⟩
      -- Since `r < 2 * m^2`, `p + M ∈ T12`, so `p + M` is incident to a bridge edge.
      have hpM_lt : p + twoPathSubdivLen m < twoPathLen m := by
        have : (r + 1) * (twoPathSubdivLen m + 1) ≤ 2 * (m * m) * (twoPathSubdivLen m + 1) :=
          Nat.mul_le_mul_right _ hrlt
        have h1 : p + twoPathSubdivLen m + 1 = (r + 1) * (twoPathSubdivLen m + 1) := by
          dsimp only [p]; ring
        have h2 : twoPathLen m = 2 * (m * m) * (twoPathSubdivLen m + 1) + twoPathSubdivLen m := by
          simp only [twoPathLen_def]; ring
        omega
      have hpM_in_T12 : p + twoPathSubdivLen m ∈ T12 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hpM_lt, by omega⟩
      have hpM_prev_not : p + twoPathSubdivLen m - 1 ∉ E_bridge := by
        intro hbr
        have hnot3 := (Finset.mem_filter.mp hbr).2
        have hm := hfwd.1 (twoPathSubdivLen m - 2) (by omega)
        have heq : p + 1 + (twoPathSubdivLen m - 2) = p + twoPathSubdivLen m - 1 := by omega
        rw [heq] at hm
        exact hnot3 (Or.inl (by omega))
      have hpM_br : p + twoPathSubdivLen m ∈ E_bridge :=
        (hT12_bridge _ hpM_in_T12).resolve_right hpM_prev_not
      obtain ⟨u', _, hcu', hbr | hbr⟩ := hE_bridge_spec _ hpM_br
      · have hu_eq : u' = u_n.1 := by
          have h2 := hfwd.2; dsimp only [u_n]; omega
        subst hu_eq
        have hnext_eq : p + twoPathSubdivLen m + 1 = (r + 1) * (twoPathSubdivLen m + 1) := by
          dsimp only [p]; ring
        rw [← hnext_eq]
        exact ⟨hbr.2, hcu'⟩
      · omega
    intro r hr
    induction r with
    | zero =>
      have h0_notbr : 0 * (twoPathSubdivLen m + 1) ∉ E_bridge := by
        intro hbr
        obtain ⟨u', _, hcu', hbr | hbr⟩ := hE_bridge_spec 0 (by simpa using hbr)
        · omega
        · have : u' = u0.1 := by omega
          subst this; omega
      obtain ⟨idx, u_n, h1, h2, h3, h4, h5⟩ := hone 0 hr u0 (by simpa using hv0) h0_notbr
      exact ⟨u0, idx, u_n, h1, h2, by simpa using hv0, h3, h4, h5⟩
    | succ r ih =>
      obtain ⟨_, idx_p, u_cur, _, _, _, _, hpM, hnext⟩ := ih (by omega)
      obtain ⟨hv_cur, hcu_cur⟩ := hnext (by omega)
      -- `(r + 1) * (M + 1)` cannot be the start of a bridge because `(r * (M + 1) + M, (r + 1) * (M
      -- + 1))`
      -- is ALREADY the unique bridge incident to `4 * u_cur + 2`!
      have hnotbr : (r + 1) * (twoPathSubdivLen m + 1) ∉ E_bridge := by
        intro hbr
        obtain ⟨u', _, _, hbr' | hbr'⟩ := hE_bridge_spec _ hbr
        · omega
        · have hu_eq : u' = u_cur.1 := by omega
          subst hu_eq
          have hprev_eq : r * (twoPathSubdivLen m + 1) + twoPathSubdivLen m + 1 =
              (r + 1) * (twoPathSubdivLen m + 1) := by ring
          have hveq : v (r * (twoPathSubdivLen m + 1) + twoPathSubdivLen m) =
              v ((r + 1) * (twoPathSubdivLen m + 1) + 1) := hpM.trans hbr'.2.symm
          have hp_le : (r + 1) * (twoPathSubdivLen m + 1) + 1 ≤ twoPathLen m := by
            have : (r + 1 + 1) * (twoPathSubdivLen m + 1) ≤
                (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have : (r + 1) * (twoPathSubdivLen m + 1) + (twoPathSubdivLen m + 1) =
                (r + 1 + 1) * (twoPathSubdivLen m + 1) := by ring
            omega
          have := hv_inj (by omega) hp_le hveq
          omega
      obtain ⟨idx, u_n, h1, h2, h3, h4, h5⟩ := hone (r + 1) hr u_cur hv_cur hnotbr
      exact ⟨u_cur, idx, u_n, h1, h2, hv_cur, h3, h4, h5⟩
  -- Assemble `u : Fin (2 * m^2 + 2) → {w // w ∈ x.host.vertices}` and `idxAt`.
  let idxAt (r : Fin (2 * (m * m) + 1)) : ℕ :=
    (hstep_r r.1 (by omega)).choose_spec.choose
  let u (j : Fin (2 * (m * m) + 2)) : {w // w ∈ x.host.vertices} :=
    if h : j.1 < 2 * (m * m) + 1 then (hstep_r j.1 (by omega)).choose else uL
  have hu0_eq : u ⟨0, by omega⟩ = u0 := by
    change (if h : (0 : ℕ) < 2 * (m * m) + 1 then (hstep_r 0 (by omega)).choose else uL) = u0
    simp only [show (0 : ℕ) < 2 * (m * m) + 1 by omega, ↓reduceDIte]
    have h0 : v 0 = 4 * (hstep_r 0 (by omega)).choose.1 + 2 :=
      (congrArg v (Nat.zero_mul _)).symm.trans
        (hstep_r 0 (by omega)).choose_spec.choose_spec.choose_spec.2.2.1
    rw [hv0] at h0
    exact Subtype.ext (by omega)
  have huL_eq : u ⟨2 * (m * m) + 1, by omega⟩ = uL := by
    simp only [u, show ¬(2 * (m * m) + 1 < 2 * (m * m) + 1) by omega, ↓reduceDIte]
  have hr_spec : ∀ r : Fin (2 * (m * m) + 1),
      idxAt r < (validArcInsts m x).length ∧
      (validArcInsts m x).getD (idxAt r) (0, 0) = ((u r.castSucc).1, (u r.succ).1) ∧
      v (r.1 * (twoPathSubdivLen m + 1)) = 4 * (u r.castSucc).1 + 2 ∧
      (∀ t < twoPathSubdivLen m - 1,
        v (r.1 * (twoPathSubdivLen m + 1) + 1 + t) =
          4 * (idxAt r * (twoPathSubdivLen m - 1) + t) + 3) ∧
      v (r.1 * (twoPathSubdivLen m + 1) + twoPathSubdivLen m) = 4 * (u r.succ).1 + 1 := by
    intro r
    have hs := (hstep_r r.1 (by omega)).choose_spec.choose_spec.choose_spec
    have hcast : u r.castSucc = (hstep_r r.1 (by omega)).choose := by
      simp only [u, Fin.val_castSucc, r.2, ↓reduceDIte]
    have hsucc_eq : u r.succ = (hstep_r r.1 (by omega)).choose_spec.choose_spec.choose := by
      by_cases hlast : r.1 < 2 * (m * m)
      · simp only [u, Fin.val_succ, show r.1 + 1 < 2 * (m * m) + 1 by omega, ↓reduceDIte]
        have hs' := (hstep_r (r.1 + 1) (by omega)).choose_spec.choose_spec.choose_spec
        have h1 := (hs.2.2.2.2.2 hlast).1
        have h2 := hs'.2.2.1
        exact Subtype.ext (by omega)
      · have hr_eq : r.1 = 2 * (m * m) := by omega
        have hur : u r.succ = uL := by
          simp only [u, Fin.val_succ, hr_eq,
            show ¬(2 * (m * m) + 1 < 2 * (m * m) + 1) by omega, ↓reduceDIte]
        rw [hur]
        have hpos : r.1 * (twoPathSubdivLen m + 1) + twoPathSubdivLen m = twoPathLen m := by
          rw [hr_eq]; simp only [twoPathLen_def]; ring
        have h1 : v (twoPathLen m) =
            4 * ((hstep_r r.1 (by omega)).choose_spec.choose_spec.choose).1 + 1 :=
          (congrArg v hpos).symm.trans hs.2.2.2.2.1
        rw [hvL] at h1
        exact Subtype.ext (by omega)
    rw [hcast, hsucc_eq]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ heq
    by_cases h1 : j₁.1 < 2 * (m * m) + 1 <;> by_cases h2 : j₂.1 < 2 * (m * m) + 1
    · have ha := (hr_spec ⟨j₁.1, h1⟩).2.2.1
      have hb := (hr_spec ⟨j₂.1, h2⟩).2.2.1
      have hveq : v (j₁.1 * (twoPathSubdivLen m + 1)) = v (j₂.1 * (twoPathSubdivLen m + 1)) := by
        rw [ha, hb]; congr 2
        exact congrArg Subtype.val (by
          change u ⟨j₁.1, by omega⟩ = u ⟨j₂.1, by omega⟩; exact heq)
      have hp1 : j₁.1 * (twoPathSubdivLen m + 1) ≤ twoPathLen m := by
        have := Nat.mul_le_mul_right (twoPathSubdivLen m + 1) (show j₁.1 + 1 ≤
          2 * (m * m) + 1 by omega)
        nlinarith
      have hp2 : j₂.1 * (twoPathSubdivLen m + 1) ≤ twoPathLen m := by
        have := Nat.mul_le_mul_right (twoPathSubdivLen m + 1) (show j₂.1 + 1 ≤
          2 * (m * m) + 1 by omega)
        nlinarith
      have hmul := hv_inj hp1 hp2 hveq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hmul)
    · exfalso
      have hj2lt := j₂.2
      have hj2 : j₂ = ⟨2 * (m * m) + 1, by omega⟩ :=
        Fin.ext (show j₂.1 = 2 * (m * m) + 1 by omega)
      rw [hj2, huL_eq] at heq
      have hcol : lookupCol x.host x.colList (u j₁).1 = m * m + 1 := by rw [heq]; exact hcuL
      by_cases hj10 : j₁.1 = 0
      · have hj1 : j₁ = ⟨0, by omega⟩ := Fin.ext hj10
        rw [hj1, hu0_eq] at hcol; omega
      · have hs := (hstep_r (j₁.1 - 1) (by omega)).choose_spec.choose_spec.choose_spec
        have hlt := (hs.2.2.2.2.2 (by omega)).2
        have hu_eq : u j₁ = (hstep_r (j₁.1 - 1) (by omega)).choose_spec.choose_spec.choose := by
          have hcur : v (j₁.1 * (twoPathSubdivLen m + 1)) = 4 * (u j₁).1 + 2 := by
            have := (hr_spec ⟨j₁.1, h1⟩).2.2.1
            simpa [Fin.eta] using this
          have hpos : (j₁.1 - 1 + 1) * (twoPathSubdivLen m + 1) =
              j₁.1 * (twoPathSubdivLen m + 1) := by congr 1; omega
          have hcur' : v (j₁.1 * (twoPathSubdivLen m + 1)) =
              4 * ((hstep_r (j₁.1 - 1) (by omega)).choose_spec.choose_spec.choose).1 + 2 :=
            (congrArg v hpos).symm.trans (hs.2.2.2.2.2 (by omega)).1
          have : 4 * (u j₁).1 + 2 =
              4 * ((hstep_r (j₁.1 - 1) (by omega)).choose_spec.choose_spec.choose).1 + 2 :=
            hcur.symm.trans hcur'
          exact Subtype.ext (by omega)
        rw [hu_eq] at hcol; omega
    · exfalso
      have hj1lt := j₁.2
      have hj1 : j₁ = ⟨2 * (m * m) + 1, by omega⟩ :=
        Fin.ext (show j₁.1 = 2 * (m * m) + 1 by omega)
      rw [hj1, huL_eq] at heq
      have hcol : lookupCol x.host x.colList (u j₂).1 = m * m + 1 := by rw [← heq]; exact hcuL
      by_cases hj20 : j₂.1 = 0
      · have hj2 : j₂ = ⟨0, by omega⟩ := Fin.ext hj20
        rw [hj2, hu0_eq] at hcol; omega
      · have hs := (hstep_r (j₂.1 - 1) (by omega)).choose_spec.choose_spec.choose_spec
        have hlt := (hs.2.2.2.2.2 (by omega)).2
        have hu_eq : u j₂ = (hstep_r (j₂.1 - 1) (by omega)).choose_spec.choose_spec.choose := by
          have hcur : v (j₂.1 * (twoPathSubdivLen m + 1)) = 4 * (u j₂).1 + 2 := by
            have := (hr_spec ⟨j₂.1, h2⟩).2.2.1
            simpa [Fin.eta] using this
          have hpos : (j₂.1 - 1 + 1) * (twoPathSubdivLen m + 1) =
              j₂.1 * (twoPathSubdivLen m + 1) := by congr 1; omega
          have hcur' : v (j₂.1 * (twoPathSubdivLen m + 1)) =
              4 * ((hstep_r (j₂.1 - 1) (by omega)).choose_spec.choose_spec.choose).1 + 2 :=
            (congrArg v hpos).symm.trans (hs.2.2.2.2.2 (by omega)).1
          have : 4 * (u j₂).1 + 2 =
              4 * ((hstep_r (j₂.1 - 1) (by omega)).choose_spec.choose_spec.choose).1 + 2 :=
            hcur.symm.trans hcur'
          exact Subtype.ext (by omega)
        rw [hu_eq] at hcol; omega
    · exact Fin.ext (by omega)
  -- Surjectivity of `r ↦ (c(u r.castSucc), c(u r.succ))` onto `splitTorusArcs m`:
  -- First show every `idx ∈ I_S` equals `idxAt r` for some `r`.
  have hI_S_eq_image : ∀ idx ∈ I_S, ∃ r : Fin (2 * (m * m) + 1), idxAt r = idx := by
    intro idx hidx
    obtain ⟨i, hi, hvi⟩ := (Finset.mem_filter.mp hidx).2
    set r := i / (twoPathSubdivLen m + 1)
    set t := i % (twoPathSubdivLen m + 1)
    have hr : r < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL_eq]; omega)
    have ht : t < twoPathSubdivLen m + 1 := Nat.mod_lt _ (by omega)
    have hi_eq : i = r * (twoPathSubdivLen m + 1) + t := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hrs := hr_spec ⟨r, hr⟩
    by_cases ht0 : t = 0
    · rw [hi_eq, ht0, add_zero, hrs.2.2.1] at hvi; omega
    · by_cases htM : t = twoPathSubdivLen m
      · rw [hi_eq, htM, hrs.2.2.2.2] at hvi; omega
      · have hmid := hrs.2.2.2.1 (t - 1) (by omega)
        have hpos : r * (twoPathSubdivLen m + 1) + 1 + (t - 1) = i := by omega
        rw [hpos, hvi] at hmid
        have hp := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega)
          (by omega : idx * (twoPathSubdivLen m - 1) + 0 =
            idxAt ⟨r, hr⟩ * (twoPathSubdivLen m - 1) + (t - 1))
        exact ⟨⟨r, hr⟩, hp.1.symm⟩
  have harc_surj : ∀ a ∈ splitTorusArcs m, ∃ r : Fin (2 * (m * m) + 1),
      (lookupCol x.host x.colList (u r.castSucc).1,
       lookupCol x.host x.colList (u r.succ).1) = a := by
    intro a ha
    obtain ⟨idx, hidx, hcol⟩ := hI_S_has_arc a ha
    obtain ⟨r, rfl⟩ := hI_S_eq_image idx hidx
    refine ⟨r, ?_⟩
    rw [(hr_spec r).2.1] at hcol
    exact hcol
  exact ⟨u, idxAt, hu0_eq, huL_eq, hr_spec, hu_inj, harc_surj⟩

end ArcBridgeDecomp


end Papers.arxiv_2301_01696
