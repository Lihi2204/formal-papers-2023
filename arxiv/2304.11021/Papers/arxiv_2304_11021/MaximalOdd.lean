module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalOddBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Maximal Odd-Order Doubly Eulerian Circulant Graphs (`thm:oddncirc`) for arXiv:2304.11021

This module formalizes the general odd-order construction (`n ≥ 23`) and the full statement of
Theorem `thm:oddncirc` from Section 2 (`sec:maximal`) of G. Erskine, T. Griggs, R. Lewis, and
J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`, lines 159–317):

- Table `table:332` interior step difference proof that `C₂.getVert i - C₁.getVert i ∈ {f+1, f+2}`
  for all `1 ≤ i < n * f`, showing `AreAvoidingWalks C₁ C₂`.
- Table `table:333` inclusion of every edge of `C₁* = C₁ + (f + 1)` inside `C₂`, proving `C₂` is
  Eulerian (noting that row `f+1, 1` in Table `table:333` on line 309 has typographical label
  `2f+2` for `2f+3`, i.e., 0-indexed block `2f+2`).
- Headline theorems `consecutiveCirculant_isDoublyEulerian`,
  `cycleComplementGraph_isDoublyEulerian`, and `thm_oddncirc`.

## Main declarations

- `Papers.arxiv_2304_11021.consecutiveCirculant_isDoublyEulerian_large`
- `Papers.arxiv_2304_11021.consecutiveCirculant_isDoublyEulerian`
- `Papers.arxiv_2304_11021.cycleComplementGraph_isDoublyEulerian`
- `Papers.arxiv_2304_11021.thm_oddncirc`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 159–317):
- `\label{thm:oddncirc}`, Tables `\ref{table:330}`, `\ref{table:331}`, `\ref{table:332}`,
  `\ref{table:333}`.

## Formalization Notes

None (the display label `2f+2` in row `f+1, 1` of Table 333 on line 309 is a typographical slip
for `2f+3` — 0-indexed block `2f + 2`; the construction itself is sound).
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

section GeneralOddCirculant

private lemma list_getElem_congr_odd {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

private lemma mul_add_lt_mul {b p m f : ℕ} (hb : b < m) (hp : p < f) :
    b * f + p < m * f := by
  have hb1 : b + 1 ≤ m := hb
  calc b * f + p < b * f + f := Nat.add_lt_add_left hp _
    _ = (b + 1) * f := by ring
    _ ≤ m * f := Nat.mul_le_mul_right f hb1

private lemma list_take_end_sum {l : List ℤ} {f p : ℕ} (hl : l.length = f)
    (hf : 10 ≤ f) (hp_lo : f - 2 ≤ p) (hp_hi : p ≤ f) :
    (l.take p).sum =
      (l.take (f - 3)).sum +
        (if p = f - 2 then l[f - 3]'(by rw [hl]; omega)
         else if p = f - 1 then
           l[f - 3]'(by rw [hl]; omega) + l[f - 2]'(by rw [hl]; omega)
         else
           l[f - 3]'(by rw [hl]; omega) + l[f - 2]'(by rw [hl]; omega) +
             l[f - 1]'(by rw [hl]; omega)) := by
  have hsucc : ∀ k (hk : k < f),
      (l.take (k + 1)).sum = (l.take k).sum + l[k]'(by rw [hl]; exact hk) := fun k hk ↦ by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hl]; exact hk), Option.toList_some,
      List.sum_append, List.sum_singleton]
  have h1 : (l.take (f - 2)).sum =
      (l.take (f - 3)).sum + l[f - 3]'(by rw [hl]; omega) := by
    have hs := hsucc (f - 3) (by omega)
    have hcon : l.take ((f - 3) + 1) = l.take (f - 2) := by congr 1; omega
    rwa [hcon] at hs
  have h2 : (l.take (f - 1)).sum =
      (l.take (f - 2)).sum + l[f - 2]'(by rw [hl]; omega) := by
    have hs := hsucc (f - 2) (by omega)
    have hcon : l.take ((f - 2) + 1) = l.take (f - 1) := by congr 1; omega
    rwa [hcon] at hs
  have h3 : (l.take f).sum =
      (l.take (f - 1)).sum + l[f - 1]'(by rw [hl]; omega) := by
    have hs := hsucc (f - 1) (by omega)
    have hcon : l.take ((f - 1) + 1) = l.take f := by congr 1; omega
    rwa [hcon] at hs
  rcases eq_or_ne p (f - 2) with rfl | hp2
  · simp only [↓reduceIte]; exact h1
  · rcases eq_or_ne p (f - 1) with rfl | hp1
    · simp only [hp2, ↓reduceIte]; rw [h2, h1, add_assoc]
    · have hpf : p = f := by omega
      simp only [hp2, hp1, ↓reduceIte]; rw [hpf, h3, h2, h1]; ring

private lemma oddCircBlockC2_getElem_0 {f b : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockC2 f b)[0]'(by rw [oddCircBlockC2_length hf]; omega) =
      if b = 0 then 2 else if b ≤ 2 * f then -(f - 1 : ℤ) else -(f : ℤ) := by
  simpa using oddCircBlockC2_getElem (b := b) (p := 0) hf (by omega)

private lemma oddCircBlockC2_getElem_f3 {f b : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockC2 f b)[f - 3]'(by rw [oddCircBlockC2_length hf]; omega) =
      if b = f + 6 ∨ b = f + 7 then -(f - 1 : ℤ) else -(f : ℤ) := by
  have h := oddCircBlockC2_getElem (b := b) (p := f - 3) hf (by omega)
  simpa [show f - 3 ≠ 0 by omega, show ¬ (f - 3 ≤ f - 4) by omega] using h

private lemma oddCircBlockC2_getElem_f2 {f b : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockC2 f b)[f - 2]'(by rw [oddCircBlockC2_length hf]; omega) =
      if b ≤ f + 7 then 2 else 3 := by
  have h := oddCircBlockC2_getElem (b := b) (p := f - 2) hf (by omega)
  simpa [show f - 2 ≠ 0 by omega, show ¬ (f - 2 ≤ f - 4) by omega,
    show f - 2 ≠ f - 3 by omega] using h

private lemma oddCircBlockC2_getElem_f1 {f b : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockC2 f b)[f - 1]'(by rw [oddCircBlockC2_length hf]; omega) =
      if b ≤ f + 5 then 3
      else if b ≤ 2 * f - 1 then 2
      else if b ≤ 2 * f + 1 then 3
      else -(f - 1 : ℤ) := by
  have h := oddCircBlockC2_getElem (b := b) (p := f - 1) hf (by omega)
  simpa [show f - 1 ≠ 0 by omega, show ¬ (f - 1 ≤ f - 4) by omega,
    show f - 1 ≠ f - 3 by omega, show f - 1 ≠ f - 2 by omega] using h

private lemma oddCircBlockB_getElem_0 {f : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockB f)[0]'(by rw [oddCircBlockB_length (by omega)]; omega) = -(f - 1 : ℤ) := by
  simpa using oddCircBlockB_getElem_ends (p := 0) hf (by omega)

private lemma oddCircBlockB_getElem_f3 {f : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockB f)[f - 3]'(by rw [oddCircBlockB_length (by omega)]; omega) = -(f : ℤ) := by
  have h := oddCircBlockB_getElem_ends (p := f - 3) hf (by omega)
  simpa [show f - 3 ≠ 0 by omega, show ¬ (f - 3 ≤ f - 4) by omega] using h

private lemma oddCircBlockB_getElem_f2 {f : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockB f)[f - 2]'(by rw [oddCircBlockB_length (by omega)]; omega) = 2 := by
  have h := oddCircBlockB_getElem_ends (p := f - 2) hf (by omega)
  simpa [show f - 2 ≠ 0 by omega, show ¬ (f - 2 ≤ f - 4) by omega,
    show f - 2 ≠ f - 3 by omega] using h

private lemma oddCircBlockB_getElem_f1 {f : ℕ} (hf : 10 ≤ f) :
    (oddCircBlockB f)[f - 1]'(by rw [oddCircBlockB_length (by omega)]; omega) = 3 := by
  have h := oddCircBlockB_getElem_ends (p := f - 1) hf (by omega)
  simpa [show f - 1 ≠ 0 by omega, show ¬ (f - 1 ≤ f - 4) by omega,
    show f - 1 ≠ f - 3 by omega, show f - 1 ≠ f - 2 by omega] using h

private def oddCircSteps1 (f : ℕ) : List ℤ :=
  ((List.range (2 * f + 3)).map (fun _ ↦ oddCircBlockB f)).flatten

private def oddCircSteps2 (f : ℕ) : List ℤ :=
  ((List.range (2 * f + 3)).map (oddCircBlockC2 f)).flatten

private lemma oddCircSteps1_length {f : ℕ} (hf : 10 ≤ f) :
    (oddCircSteps1 f).length = (2 * f + 3) * f :=
  flatten_range_length (2 * f + 3) f (fun _ ↦ oddCircBlockB f)
    (fun _ _ ↦ oddCircBlockB_length (by omega))

private lemma oddCircSteps2_length {f : ℕ} (hf : 10 ≤ f) :
    (oddCircSteps2 f).length = (2 * f + 3) * f :=
  flatten_range_length (2 * f + 3) f (oddCircBlockC2 f) (fun b _ ↦ oddCircBlockC2_length hf b)

private lemma oddCircSteps1_adj {f : ℕ} (hf : 10 ≤ f) :
    ∀ d ∈ oddCircSteps1 f, (consecutiveCirculant (2 * f + 3) f).Adj 0 (d : ZMod (2 * f + 3)) := by
  intro d hd
  simp only [oddCircSteps1, List.mem_flatten, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨l, ⟨b, _, rfl⟩, hdl⟩
  obtain ⟨h1, h2⟩ := oddCircBlockB_mem_natAbs hf hdl
  exact consec_adj_of_natAbs (by omega) h1 h2

private lemma oddCircSteps2_adj {f : ℕ} (hf : 10 ≤ f) :
    ∀ d ∈ oddCircSteps2 f, (consecutiveCirculant (2 * f + 3) f).Adj 0 (d : ZMod (2 * f + 3)) := by
  intro d hd
  simp only [oddCircSteps2, List.mem_flatten, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨l, ⟨b, _, rfl⟩, hdl⟩
  obtain ⟨h1, h2⟩ := oddCircBlockC2_mem_natAbs hf b hdl
  exact consec_adj_of_natAbs (by omega) h1 h2

private lemma oddCircSteps1_sum {f : ℕ} (hf : 10 ≤ f) :
    ((oddCircSteps1 f).sum : ZMod (2 * f + 3)) = 0 := by
  dsimp only [oddCircSteps1]
  rw [oddCircSum_blockB_prefix_zmod hf (2 * f + 3)]
  exact ZMod.natCast_self (2 * f + 3)

private lemma oddCircSteps2_sum {f : ℕ} (hf : 10 ≤ f) :
    ((oddCircSteps2 f).sum : ZMod (2 * f + 3)) = 0 := by
  dsimp only [oddCircSteps2]
  rw [oddCircSum_blkC2_prefix_zmod hf (2 * f + 3) (le_refl _)]
  have h1 : ¬ 2 * f + 3 ≤ 2 * f := by omega
  simp [h1]

private lemma oddCircSteps1_take {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3) (hp : p ≤ f) :
    (oddCircSteps1 f).take (b * f + p) =
      ((List.range b).map (fun _ ↦ oddCircBlockB f)).flatten ++ (oddCircBlockB f).take p :=
  flatten_range_take (2 * f + 3) f (fun _ ↦ oddCircBlockB f)
    (fun _ _ ↦ oddCircBlockB_length (by omega)) hb hp

private lemma oddCircSteps2_take {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3) (hp : p ≤ f) :
    (oddCircSteps2 f).take (b * f + p) =
      ((List.range b).map (oddCircBlockC2 f)).flatten ++ (oddCircBlockC2 f b).take p :=
  flatten_range_take (2 * f + 3) f (oddCircBlockC2 f) (fun k _ ↦ oddCircBlockC2_length hf k) hb hp

private lemma oddCircSteps1_getElem {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3) (hp : p < f) :
    (oddCircSteps1 f)[b * f + p]'(by
        rw [oddCircSteps1_length hf]; exact mul_add_lt_mul hb hp) =
      (oddCircBlockB f)[p]'(by rw [oddCircBlockB_length (by omega)]; exact hp) :=
  flatten_range_getElem (2 * f + 3) f (fun _ ↦ oddCircBlockB f)
    (fun _ _ ↦ oddCircBlockB_length (by omega)) hb hp

private lemma oddCircSteps2_getElem {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3) (hp : p < f) :
    (oddCircSteps2 f)[b * f + p]'(by
        rw [oddCircSteps2_length hf]; exact mul_add_lt_mul hb hp) =
      (oddCircBlockC2 f b)[p]'(by rw [oddCircBlockC2_length hf]; exact hp) :=
  flatten_range_getElem (2 * f + 3) f (oddCircBlockC2 f)
    (fun k _ ↦ oddCircBlockC2_length hf k) hb hp

private def oddCircC1 {f : ℕ} (hf : 10 ≤ f) :
    (consecutiveCirculant (2 * f + 3) f).Walk 0 0 :=
  (walkFromSteps 0 (oddCircSteps1 f) (oddCircSteps1_adj hf)).copy rfl (by
    simp [oddCircSteps1_sum hf])

private def oddCircC2 {f : ℕ} (hf : 10 ≤ f) :
    (consecutiveCirculant (2 * f + 3) f).Walk 0 0 :=
  (walkFromSteps 0 (oddCircSteps2 f) (oddCircSteps2_adj hf)).copy rfl (by
    simp [oddCircSteps2_sum hf])

private lemma oddCircC1_length {f : ℕ} (hf : 10 ≤ f) :
    (oddCircC1 hf).length = (2 * f + 3) * f := by
  dsimp only [oddCircC1]
  rw [Walk.length_copy, walkFromSteps_length, oddCircSteps1_length hf]

private lemma oddCircC2_length {f : ℕ} (hf : 10 ≤ f) :
    (oddCircC2 hf).length = (2 * f + 3) * f := by
  dsimp only [oddCircC2]
  rw [Walk.length_copy, walkFromSteps_length, oddCircSteps2_length hf]

private lemma oddCircC1_getVert {f : ℕ} (hf : 10 ≤ f) (i : ℕ) :
    (oddCircC1 hf).getVert i = (((oddCircSteps1 f).take i).sum : ZMod (2 * f + 3)) := by
  dsimp only [oddCircC1]
  rw [Walk.getVert_copy, walkFromSteps_getVert, zero_add]

private lemma oddCircC2_getVert {f : ℕ} (hf : 10 ≤ f) (i : ℕ) :
    (oddCircC2 hf).getVert i = (((oddCircSteps2 f).take i).sum : ZMod (2 * f + 3)) := by
  dsimp only [oddCircC2]
  rw [Walk.getVert_copy, walkFromSteps_getVert, zero_add]

private lemma oddCircC1_edges {f : ℕ} (hf : 10 ≤ f) :
    (oddCircC1 hf).edges =
      (walkFromSteps 0 (oddCircSteps1 f) (oddCircSteps1_adj hf)).edges := by
  dsimp only [oddCircC1]; rw [Walk.edges_copy]

private lemma oddCircC2_edges {f : ℕ} (hf : 10 ≤ f) :
    (oddCircC2 hf).edges =
      (walkFromSteps 0 (oddCircSteps2 f) (oddCircSteps2_adj hf)).edges := by
  dsimp only [oddCircC2]; rw [Walk.edges_copy]

private lemma oddCircC1_isEulerian {f : ℕ} (hf : 10 ≤ f) :
    (oddCircC1 hf).IsEulerian := by
  classical
  let n := 2 * f + 3
  have : NeZero n := ⟨by omega⟩
  let G := consecutiveCirculant n f
  let w1 := walkFromSteps 0 (oddCircSteps1 f) (oddCircSteps1_adj hf)
  have hcard : G.edgeFinset.card = n * f := consecutiveCirculant_edgeFinset_card (by omega)
  have hsub : G.edgeFinset ⊆ (oddCircC1 hf).edges.toFinset := by
    intro e he
    induction e using Sym2.ind with | _ v₁ v₂ =>
      have hadj : G.Adj v₁ v₂ := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rw [consecutiveCirculant_adj] at hadj
      obtain ⟨hne, k, hk1, hkf, hdiff⟩ := hadj
      obtain ⟨j, hjf, hBj⟩ := oddCircBlockB_mem_abs hf hk1 hkf
      have hstep_cases : ∃ u₀ u₁ : ZMod n, s(u₀, u₁) = s(v₁, v₂) ∧
          u₁ - u₀ =
            ((oddCircBlockB f)[j]'(by
              rw [oddCircBlockB_length (by omega)]; exact hjf) : ZMod n) := by
        have hvu : ∃ w₀ w₁ : ZMod n, s(w₀, w₁) = s(v₁, v₂) ∧
            (w₁ - w₀ = (k : ZMod n) ∨ w₁ - w₀ = -(k : ZMod n)) := by
          rcases hdiff with h | h | h | h
          · exact ⟨v₂, v₁, Sym2.eq_swap, Or.inl h⟩
          · exact ⟨v₂, v₁, Sym2.eq_swap, Or.inr h⟩
          · exact ⟨v₁, v₂, rfl, Or.inl h⟩
          · exact ⟨v₁, v₂, rfl, Or.inr h⟩
        rcases hvu with ⟨w₀, w₁, hsw, hwk⟩
        rcases hBj with hBp | hBn
        · rw [hBp]
          rcases hwk with hk_pos | hk_neg
          · exact ⟨w₀, w₁, hsw, by simpa using hk_pos⟩
          · refine ⟨w₁, w₀, Sym2.eq_swap.trans hsw, ?_⟩
            have : w₀ - w₁ = -(w₁ - w₀) := by ring
            rw [this, hk_neg, neg_neg]; simp
        · rw [hBn]
          rcases hwk with hk_pos | hk_neg
          · refine ⟨w₁, w₀, Sym2.eq_swap.trans hsw, ?_⟩
            have : w₀ - w₁ = -(w₁ - w₀) := by ring
            rw [this, hk_pos]; simp
          · exact ⟨w₀, w₁, hsw, by simpa using hk_neg⟩
      rcases hstep_cases with ⟨u₀, u₁, hsw, hdu⟩
      obtain ⟨h_off, hh_off⟩ : ∃ x : ZMod n, x = (((oddCircBlockB f).take j).sum : ZMod n) :=
        ⟨_, rfl⟩
      obtain ⟨b, hb_lt, hb_eq⟩ : ∃ b : ℕ, b < 2 * f + 3 ∧ (b : ZMod n) = u₀ - h_off :=
        ⟨(u₀ - h_off).val, ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
      obtain ⟨idx, hidx_eq⟩ : ∃ idx : ℕ, idx = b * f + j := ⟨_, rfl⟩
      have hidx_nf : idx < (2 * f + 3) * f := by rw [hidx_eq]; exact mul_add_lt_mul hb_lt hjf
      have hidx_w : idx < w1.edges.length := by
        rw [Walk.length_edges, walkFromSteps_length, oddCircSteps1_length hf]
        exact hidx_nf
      have htake_sum : (((oddCircSteps1 f).take idx).sum : ZMod n) = u₀ := by
        rw [hidx_eq, oddCircSteps1_take hf hb_lt (by omega), List.sum_append, Int.cast_add,
          oddCircSum_blockB_prefix_zmod hf b, hb_eq, ← hh_off]
        change (u₀ - h_off) + h_off = u₀
        ring
      have hstep_val : (oddCircSteps1 f)[idx]'(by rw [oddCircSteps1_length hf]; exact hidx_nf) =
          (oddCircBlockB f)[j]'(by rw [oddCircBlockB_length (by omega)]; exact hjf) := by
        have hcon : (oddCircSteps1 f)[idx]'(by rw [oddCircSteps1_length hf]; exact hidx_nf) =
            (oddCircSteps1 f)[b * f + j]'(by
              rw [oddCircSteps1_length hf]; exact mul_add_lt_mul hb_lt hjf) := by
          congr 1
        rw [hcon]
        exact oddCircSteps1_getElem hf hb_lt hjf
      have he_eq : w1.edges[idx]'hidx_w = s(v₁, v₂) := by
        rw [walkFromSteps_getElem_edges 0 (oddCircSteps1 f) (oddCircSteps1_adj hf) idx hidx_w,
          zero_add, htake_sum, hstep_val, ← hdu]
        have hu1 : u₀ + (u₁ - u₀) = u₁ := by ring
        rw [hu1]
        exact hsw
      rw [List.mem_toFinset, oddCircC1_edges hf, ← he_eq]
      exact List.getElem_mem hidx_w
  have hnd : (oddCircC1 hf).edges.Nodup := by
    have hcard_le : (oddCircC1 hf).edges.length ≤ (oddCircC1 hf).edges.dedup.length := by
      rw [(oddCircC1 hf).length_edges, oddCircC1_length hf, ← hcard]
      refine (Finset.card_le_card hsub).trans ?_
      rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    have hdedup := (List.dedup_sublist (oddCircC1 hf).edges).eq_of_length
      (Nat.le_antisymm (List.dedup_sublist _).length_le hcard_le)
    rw [← hdedup]
    exact List.nodup_dedup _
  exact (⟨hnd⟩ : (oddCircC1 hf).IsTrail).isEulerian_of_forall_mem fun e he ↦
    List.mem_toFinset.mp (hsub (mem_edgeFinset.mpr he))

private lemma oddCircC1_C2_avoiding {f : ℕ} (hf : 10 ≤ f) :
    (consecutiveCirculant (2 * f + 3) f).AreAvoidingWalks (oddCircC1 hf) (oddCircC2 hf) := by
  let n := 2 * f + 3
  have : NeZero n := ⟨by omega⟩
  let G := consecutiveCirculant n f
  refine ⟨(oddCircC1_length hf).trans (oddCircC2_length hf).symm, fun i hi1 hilt ↦ ?_⟩
  rw [oddCircC1_length hf] at hilt
  have hk_ne : (oddCircC2 hf).getVert i - (oddCircC1 hf).getVert i = ((f + 1 : ℕ) : ZMod n) ∨
      (oddCircC2 hf).getVert i - (oddCircC1 hf).getVert i = ((f + 2 : ℕ) : ZMod n) →
      (oddCircC1 hf).getVert i ≠ (oddCircC2 hf).getVert i ∧
        ¬ G.Adj ((oddCircC1 hf).getVert i) ((oddCircC2 hf).getVert i) := by
    rintro (hd | hd)
    · refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
      · rw [heq, sub_self] at hd
        have hne : ((0 : ℕ) : ZMod n) ≠ ((f + 1 : ℕ) : ZMod n) :=
          zmod_nat_ne_odd (by omega) (by omega) (by omega)
        exact hne (by simpa using hd)
      · rw [consecutiveCirculant_adj_iff_sub_ne (by omega)] at hadj
        exact hadj.2.1 hd
    · refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
      · rw [heq, sub_self] at hd
        have hne : ((0 : ℕ) : ZMod n) ≠ ((f + 2 : ℕ) : ZMod n) :=
          zmod_nat_ne_odd (by omega) (by omega) (by omega)
        exact hne (by simpa using hd)
      · rw [consecutiveCirculant_adj_iff_sub_ne (by omega)] at hadj
        exact hadj.2.2 hd
  apply hk_ne
  obtain ⟨b, hb_def⟩ : ∃ b, b = (i - 1) / f := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p, p = (i - 1) % f + 1 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (i - 1) f
  have hi_eq : i = b * f + p := by
    rw [hb_def, hp_def]
    rw [Nat.mul_comm] at hdm
    omega
  have hi_sub : i - 1 < (2 * f + 3) * f := by omega
  have hb_lt : b < 2 * f + 3 := by
    rw [hb_def]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi_sub)
  have hp1 : 1 ≤ p := by rw [hp_def]; omega
  have hpf : p ≤ f := by
    rw [hp_def]
    have := Nat.mod_lt (i - 1) (by omega : 0 < f)
    omega
  have hnot_last : ¬ (b = 2 * f + 2 ∧ p = f) := by
    rintro ⟨hb_last, hp_last⟩
    rw [hb_last, hp_last] at hi_eq
    have : (2 * f + 2) * f + f = (2 * f + 3) * f := by ring
    omega
  rw [hi_eq, oddCircC1_getVert hf, oddCircC2_getVert hf,
    oddCircSteps1_take hf hb_lt hpf, oddCircSteps2_take hf hb_lt hpf,
    List.sum_append, List.sum_append, Int.cast_add, Int.cast_add,
    oddCircSum_blockB_prefix_zmod hf b, oddCircSum_blkC2_prefix_zmod hf b hb_lt.le]
  have hn0 : (2 * (f : ZMod n) + 3 : ZMod n) = 0 := by
    have h := ZMod.natCast_self n
    dsimp [n] at h
    push_cast at h
    exact h
  by_cases hpm : p ≤ f - 3
  · have hblk_diff := oddCirc_take_mid_eq hf hb_lt hp1 hpm
    have hcast_diff :
        (((oddCircBlockC2 f b).take p).sum : ZMod n) -
          (((oddCircBlockB f).take p).sum : ZMod n) =
          (((oddCircBlockC2 f b).take p).sum - ((oddCircBlockB f).take p).sum : ℤ) := by
      push_cast; rfl
    have halg : ∀ x₁ x₂ y₁ y₂ : ZMod n,
        (x₂ + y₂) - (x₁ + y₁) = (x₂ - x₁) + (y₂ - y₁) := fun _ _ _ _ ↦ by ring
    rw [halg, hcast_diff, hblk_diff]
    rcases eq_or_ne b 0 with rfl | hb0
    · left; simp
    · by_cases hb2f : b ≤ 2 * f
      · left
        simp only [hb0, ↓reduceIte, hb2f]
        push_cast; ring
      · rcases eq_or_ne b (2 * f + 1) with rfl | hb1
        · left
          simp only [show ¬ (2 * f + 1 = 0) by omega,
            show ¬ (2 * f + 1 ≤ 2 * f) by omega, ↓reduceIte]
          push_cast; linear_combination -hn0
        · have hb2 : b = 2 * f + 2 := by omega
          subst hb2
          left
          simp only [show ¬ (2 * f + 2 = 0) by omega,
            show ¬ (2 * f + 2 ≤ 2 * f) by omega,
            show ¬ (2 * f + 2 = 2 * f + 1) by omega, ↓reduceIte]
          push_cast; linear_combination -hn0
  · have hB_take := list_take_end_sum (oddCircBlockB_length (by omega)) hf (by omega) hpf
    have hC2_take := list_take_end_sum (oddCircBlockC2_length hf b) hf (by omega) hpf
    have hmid_diff := oddCirc_take_mid_eq hf hb_lt (by omega : 1 ≤ f - 3) (le_refl _)
    rw [hB_take, hC2_take]
    have hhal : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : ZMod n,
        (x₂ + (y₂ + z₂)) - (x₁ + (y₁ + z₁)) = (x₂ - x₁) + (y₂ - y₁) + (z₂ - z₁) :=
      fun _ _ _ _ _ _ ↦ by ring
    push_cast
    rw [hhal]
    have hmid_diff_cast := congrArg (Int.cast (R := ZMod n)) hmid_diff
    push_cast at hmid_diff_cast
    rw [hmid_diff_cast, oddCircBlockC2_getElem_f3 hf, oddCircBlockC2_getElem_f2 hf,
      oddCircBlockC2_getElem_f1 hf, oddCircBlockB_getElem_f3 hf, oddCircBlockB_getElem_f2 hf,
      oddCircBlockB_getElem_f1 hf]
    rcases eq_or_ne b 0 with rfl | hb0
    · left
      simp only [↓reduceIte, show ¬ ((0 : ℕ) = f + 6 ∨ 0 = f + 7) by omega,
        show (0 : ℕ) ≤ f + 7 by omega, show (0 : ℕ) ≤ f + 5 by omega]
      split_ifs <;> push_cast <;> ring
    · by_cases hbf5 : b ≤ f + 5
      · left
        simp only [hb0, ↓reduceIte, show b ≤ 2 * f by omega,
          show ¬ (b = f + 6 ∨ b = f + 7) by omega, show b ≤ f + 7 by omega, hbf5]
        split_ifs <;> push_cast <;> ring
      · by_cases hbf7 : b ≤ f + 7
        · have h67 : b = f + 6 ∨ b = f + 7 := by omega
          simp only [hb0, ↓reduceIte, show b ≤ 2 * f by omega, h67, hbf7, hbf5,
            show b ≤ 2 * f - 1 by omega]
          rcases eq_or_ne p (f - 2) with rfl | hp2
          · right; simp; ring
          · rcases eq_or_ne p (f - 1) with rfl | hp1'
            · right; simp [hp2]; ring
            · left; simp [hp2, hp1']; ring
        · by_cases hbf2 : b ≤ 2 * f - 1
          · simp only [hb0, ↓reduceIte, show b ≤ 2 * f by omega,
              show ¬ (b = f + 6 ∨ b = f + 7) by omega, hbf7, hbf5, hbf2]
            rcases eq_or_ne p (f - 2) with rfl | hp2
            · left; simp; ring
            · rcases eq_or_ne p (f - 1) with rfl | hp1'
              · right; simp [hp2]; ring
              · left; simp [hp2, hp1']; ring
          · rcases eq_or_ne b (2 * f) with rfl | hb2f
            · simp only [hb0, ↓reduceIte, show 2 * f ≤ 2 * f by omega,
                show ¬ (2 * f = f + 6 ∨ 2 * f = f + 7) by omega, hbf7, hbf5, hbf2]
              rcases eq_or_ne p (f - 2) with rfl | hp2
              · left; simp; ring
              · rcases eq_or_ne p (f - 1) with rfl | hp1'
                · right; simp [hp2]; ring
                · right; simp [hp2, hp1']; ring
            · rcases eq_or_ne b (2 * f + 1) with rfl | hb1
              · simp only [hb0, ↓reduceIte, show ¬ (2 * f + 1 ≤ 2 * f) by omega,
                  show ¬ (2 * f + 1 = f + 6 ∨ 2 * f + 1 = f + 7) by omega, hbf7, hbf5, hbf2,
                  show 2 * f + 1 ≤ 2 * f + 1 by omega]
                rcases eq_or_ne p (f - 2) with rfl | hp2
                · left; simp; linear_combination -hn0
                · rcases eq_or_ne p (f - 1) with rfl | hp1'
                  · right; simp [hp2]; linear_combination -hn0
                  · right; simp [hp2, hp1']; linear_combination -hn0
              · have hb2 : b = 2 * f + 2 := by omega
                subst hb2
                simp only [hb0, ↓reduceIte, show ¬ (2 * f + 2 ≤ 2 * f) by omega,
                  show ¬ (2 * f + 2 = 2 * f + 1) by omega,
                  show ¬ (2 * f + 2 = f + 6 ∨ 2 * f + 2 = f + 7) by omega, hbf7, hbf5, hbf2,
                  show ¬ (2 * f + 2 ≤ 2 * f + 1) by omega]
                rcases eq_or_ne p (f - 2) with rfl | hp2
                · left; simp; linear_combination -hn0
                · have hp_ne_f : p ≠ f := fun hp_f ↦ hnot_last ⟨rfl, hp_f⟩
                  have hpf' : p = f - 1 := by omega
                  rw [hpf']
                  right
                  simp [show f - 1 ≠ f - 2 by omega]
                  linear_combination -hn0

private lemma oddCircSum_blkC2_prefix_le {f b : ℕ} (hf : 10 ≤ f) (hb0 : b ≠ 0)
    (hb : b ≤ 2 * f) :
    (((List.range b).map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) =
      ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) := by
  rw [oddCircSum_blkC2_prefix_zmod hf b (by omega),
    ite_eq_right_of_eq_false _ _ (eq_false hb0), ite_eq_left_of_eq_true _ _ (eq_true hb)]

private lemma oddCircSum_blkC2_prefix_2f1 {f : ℕ} (hf : 10 ≤ f) :
    (((List.range (2 * f + 1)).map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) =
      ((f : ℕ) : ZMod (2 * f + 3)) := by
  rw [oddCircSum_blkC2_prefix_zmod hf (2 * f + 1) (by omega),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private lemma oddCircSum_blkC2_prefix_2f2 {f : ℕ} (hf : 10 ≤ f) :
    (((List.range (2 * f + 2)).map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) =
      ((f + 1 : ℕ) : ZMod (2 * f + 3)) := by
  rw [oddCircSum_blkC2_prefix_zmod hf (2 * f + 2) (by omega),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private lemma oddCircBlockC2_getElem_0_mid {f b : ℕ} (hf : 10 ≤ f) (hb0 : b ≠ 0)
    (hb : b ≤ 2 * f) :
    (oddCircBlockC2 f b)[0]'(by rw [oddCircBlockC2_length hf]; omega) = -(f - 1 : ℤ) := by
  rw [oddCircBlockC2_getElem_0 hf,
    ite_eq_right_of_eq_false _ _ (eq_false hb0), ite_eq_left_of_eq_true _ _ (eq_true hb)]

private lemma oddCircBlockC2_getElem_0_end {f b : ℕ} (hf : 10 ≤ f) (hb : ¬ b ≤ 2 * f) :
    (oddCircBlockC2 f b)[0]'(by rw [oddCircBlockC2_length hf]; omega) = -(f : ℤ) := by
  rw [oddCircBlockC2_getElem_0 hf,
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false hb)]

private lemma oddCircBlockC2_getElem_f3_mem {f b : ℕ} (hf : 10 ≤ f)
    (hb : b = f + 6 ∨ b = f + 7) :
    (oddCircBlockC2 f b)[f - 3]'(by rw [oddCircBlockC2_length hf]; omega) = -(f - 1 : ℤ) := by
  rw [oddCircBlockC2_getElem_f3 hf, ite_eq_left_of_eq_true _ _ (eq_true hb)]

private lemma oddCircBlockC2_getElem_f3_ne {f b : ℕ} (hf : 10 ≤ f)
    (hb0 : b ≠ f + 6) (hb1 : b ≠ f + 7) :
    (oddCircBlockC2 f b)[f - 3]'(by rw [oddCircBlockC2_length hf]; omega) = -(f : ℤ) := by
  rw [oddCircBlockC2_getElem_f3 hf, ite_eq_right_of_eq_false _ _ (eq_false (by tauto))]

private lemma oddCircBlockC2_getElem_f2_le {f b : ℕ} (hf : 10 ≤ f) (hb : b ≤ f + 7) :
    (oddCircBlockC2 f b)[f - 2]'(by rw [oddCircBlockC2_length hf]; omega) = 2 := by
  rw [oddCircBlockC2_getElem_f2 hf, ite_eq_left_of_eq_true _ _ (eq_true hb)]

private lemma oddCircBlockC2_getElem_f2_gt {f b : ℕ} (hf : 10 ≤ f) (hb : ¬ b ≤ f + 7) :
    (oddCircBlockC2 f b)[f - 2]'(by rw [oddCircBlockC2_length hf]; omega) = 3 := by
  rw [oddCircBlockC2_getElem_f2 hf, ite_eq_right_of_eq_false _ _ (eq_false hb)]

private lemma oddCircBlockC2_getElem_f1_hi {f b : ℕ} (hf : 10 ≤ f) (hb1 : ¬ b ≤ 2 * f - 1)
    (hb2 : b ≤ 2 * f + 1) :
    (oddCircBlockC2 f b)[f - 1]'(by rw [oddCircBlockC2_length hf]; omega) = 3 := by
  rw [oddCircBlockC2_getElem_f1 hf, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false hb1), ite_eq_left_of_eq_true _ _ (eq_true hb2)]

private lemma oddCircBlockC2_getElem_f1_last {f b : ℕ} (hf : 10 ≤ f) (hb : ¬ b ≤ 2 * f + 1) :
    (oddCircBlockC2 f b)[f - 1]'(by rw [oddCircBlockC2_length hf]; omega) = -(f - 1 : ℤ) := by
  rw [oddCircBlockC2_getElem_f1 hf, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false hb)]

private lemma oddCircC2_prefix_mid_diff {f : ℕ} (hf : 10 ≤ f) {b p : ℕ}
    (hb : b < 2 * f + 3) (hp1 : 1 ≤ p) (hpf : p ≤ f - 3) :
    (((List.range b).map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
      (((oddCircBlockC2 f b).take p).sum : ZMod (2 * f + 3)) =
      ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
        (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) := by
  have hn0 : (2 * (f : ZMod (2 * f + 3)) + 3 : ZMod (2 * f + 3)) = 0 := by
    have h := ZMod.natCast_self (2 * f + 3)
    push_cast at h
    exact h
  have hmid := oddCirc_take_mid_eq hf hb hp1 hpf
  have hsub := congrArg (Int.cast (R := ZMod (2 * f + 3))) hmid
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hsub
    rw [List.range_zero, List.map_nil, List.flatten_nil, List.sum_nil, Int.cast_zero, zero_add]
    push_cast at hsub ⊢
    linear_combination hsub
  · by_cases hb2f : b ≤ 2 * f
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb0),
        ite_eq_left_of_eq_true _ _ (eq_true hb2f)] at hsub
      rw [oddCircSum_blkC2_prefix_le hf hb0 hb2f]
      push_cast at hsub ⊢
      linear_combination hsub
    · rcases eq_or_ne b (2 * f + 1) with rfl | hb1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb0),
          ite_eq_right_of_eq_false _ _ (eq_false hb2f)] at hsub
        rw [oddCircSum_blkC2_prefix_2f1 hf]
        push_cast at hsub ⊢
        linear_combination hsub - hn0
      · have hb2 : b = 2 * f + 2 := by omega
        subst hb2
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false hb2f)] at hsub
        rw [oddCircSum_blkC2_prefix_2f2 hf]
        push_cast at hsub ⊢
        linear_combination hsub - hn0

private lemma oddCircC2_end_hit {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3) (hp : p < f)
    (hp_not_mid : ¬ (1 ≤ p ∧ p ≤ f - 4)) :
    ∃ b' p' : ℕ, ∃ (_hb' : b' < 2 * f + 3) (hp' : p' < f),
      s(((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)),
        ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) +
          ((oddCircBlockB f)[p]'(by
            rw [oddCircBlockB_length (by omega)]; exact hp) : ZMod (2 * f + 3))) =
        s((((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
            (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)),
          (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
            (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) +
            ((oddCircBlockC2 f b')[p']'(by
              rw [oddCircBlockC2_length hf]; exact hp') : ZMod (2 * f + 3))) := by
  have hit : ∀ (b' p' : ℕ) (hb' : b' < 2 * f + 3) (hp' : p' < f),
      (((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) =
        (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
          (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) ∧
       ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) +
          ((oddCircBlockB f)[p]'(by
            rw [oddCircBlockB_length (by omega)]; exact hp) : ZMod (2 * f + 3)) =
        (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
          (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) +
          ((oddCircBlockC2 f b')[p']'(by
            rw [oddCircBlockC2_length hf]; exact hp') : ZMod (2 * f + 3))) →
      ∃ b' p' : ℕ, ∃ (_hb' : b' < 2 * f + 3) (hp' : p' < f),
        s(((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
            (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)),
          ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
            (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) +
            ((oddCircBlockB f)[p]'(by
              rw [oddCircBlockB_length (by omega)]; exact hp) : ZMod (2 * f + 3))) =
          s((((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
              (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)),
            (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
              (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) +
              ((oddCircBlockC2 f b')[p']'(by
                rw [oddCircBlockC2_length hf]; exact hp') : ZMod (2 * f + 3))) :=
    fun b' p' hb' hp' ⟨h1, h2⟩ ↦ ⟨b', p', hb', hp', by rw [h2, h1]⟩
  have hn0 : (2 * (f : ZMod (2 * f + 3)) + 3 : ZMod (2 * f + 3)) = 0 := by
    have h := ZMod.natCast_self (2 * f + 3)
    push_cast at h
    exact h
  have hf3_sum := oddCircBlockB_take_f3_zmod hf
  have hC2_f3 : ∀ b' < 2 * f + 3,
      (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
        (((oddCircBlockC2 f b').take (f - 3)).sum : ZMod (2 * f + 3)) =
        ((b' + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take (f - 3)).sum : ZMod (2 * f + 3)) :=
    fun b' hb' ↦ oddCircC2_prefix_mid_diff hf hb' (by omega) (le_refl _)
  have hC2_f2 : ∀ b' < 2 * f + 3,
      (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
        (((oddCircBlockC2 f b').take (f - 2)).sum : ZMod (2 * f + 3)) =
        (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
        (((oddCircBlockC2 f b').take (f - 3)).sum : ZMod (2 * f + 3)) +
          ((oddCircBlockC2 f b')[f - 3]'(by
            rw [oddCircBlockC2_length hf]; omega) : ZMod (2 * f + 3)) := by
    intro b' _
    rw [show f - 2 = (f - 3) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by rw [oddCircBlockC2_length hf]; omega),
      Option.toList_some, List.sum_append, List.sum_singleton, Int.cast_add]
    ring
  have hC2_f1 : ∀ b' < 2 * f + 3,
      (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
        (((oddCircBlockC2 f b').take (f - 1)).sum : ZMod (2 * f + 3)) =
        (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
        (((oddCircBlockC2 f b').take (f - 2)).sum : ZMod (2 * f + 3)) +
          ((oddCircBlockC2 f b')[f - 2]'(by
            rw [oddCircBlockC2_length hf]; omega) : ZMod (2 * f + 3)) := by
    intro b' _
    rw [show f - 1 = (f - 2) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by rw [oddCircBlockC2_length hf]; omega),
      Option.toList_some, List.sum_append, List.sum_singleton, Int.cast_add]
    ring
  have hB_f2 : ((oddCircBlockB f).take (f - 2)).sum =
      ((oddCircBlockB f).take (f - 3)).sum + (-(f : ℤ)) := by
    rw [show f - 2 = (f - 3) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by rw [oddCircBlockB_length (by omega)]; omega),
      Option.toList_some, List.sum_append, List.sum_singleton, oddCircBlockB_getElem_f3 hf]
  have hB_f1 : ((oddCircBlockB f).take (f - 1)).sum =
      ((oddCircBlockB f).take (f - 3)).sum + (-(f : ℤ) + 2) := by
    rw [show f - 1 = (f - 2) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem (by rw [oddCircBlockB_length (by omega)]; omega),
      Option.toList_some, List.sum_append, List.sum_singleton, hB_f2, oddCircBlockB_getElem_f2 hf]
    ring
  rcases eq_or_ne p 0 with rfl | hp0
  · have hB0 := oddCircBlockB_getElem_0 hf
    rcases eq_or_ne b 0 with rfl | hb0
    · apply hit (f + 7) (f - 3) (by omega) (by omega)
      rw [hC2_f3 (f + 7) (by omega), hf3_sum, oddCircBlockC2_getElem_f3_mem hf (.inr rfl), hB0,
        List.take_zero, List.sum_nil, Int.cast_zero, add_zero]
      push_cast; constructor <;> linear_combination -hn0
    · by_cases hb2f : b ≤ 2 * f
      · apply hit b 0 hb (by omega)
        rw [oddCircSum_blkC2_prefix_le hf hb0 hb2f,
          oddCircBlockC2_getElem_0_mid hf hb0 hb2f, hB0,
          List.take_zero, List.take_zero, List.sum_nil, Int.cast_zero, add_zero]
        exact ⟨rfl, rfl⟩
      · rcases eq_or_ne b (2 * f + 1) with rfl | hb1
        · apply hit (2 * f + 2) (f - 1) (by omega) (by omega)
          rw [hC2_f1 (2 * f + 2) (by omega), hC2_f2 (2 * f + 2) (by omega),
            hC2_f3 (2 * f + 2) (by omega), hf3_sum,
            oddCircBlockC2_getElem_f3_ne hf (by omega) (by omega),
            oddCircBlockC2_getElem_f2_gt hf (by omega),
            oddCircBlockC2_getElem_f1_last hf (by omega), hB0,
            List.take_zero, List.sum_nil, Int.cast_zero, add_zero]
          push_cast; constructor <;> ring
        · have hb2 : b = 2 * f + 2 := by omega
          subst hb2
          apply hit (f + 6) (f - 3) (by omega) (by omega)
          rw [hC2_f3 (f + 6) (by omega), hf3_sum, oddCircBlockC2_getElem_f3_mem hf (.inl rfl), hB0,
            List.take_zero, List.sum_nil, Int.cast_zero, add_zero]
          push_cast; constructor <;> ring
  · rcases eq_or_ne p (f - 3) with rfl | hp3
    · have hBf3 := oddCircBlockB_getElem_f3 hf
      rcases eq_or_ne b (f + 6) with rfl | hb6
      · apply hit (2 * f + 1) 0 (by omega) (by omega)
        rw [oddCircSum_blkC2_prefix_2f1 hf,
          oddCircBlockC2_getElem_0_end hf (by omega), hf3_sum, hBf3,
          List.take_zero, List.sum_nil, Int.cast_zero, add_zero]
        push_cast; constructor <;> linear_combination hn0
      · rcases eq_or_ne b (f + 7) with rfl | hb7
        · apply hit (2 * f + 2) 0 (by omega) (by omega)
          rw [oddCircSum_blkC2_prefix_2f2 hf,
            oddCircBlockC2_getElem_0_end hf (by omega), hf3_sum, hBf3,
            List.take_zero, List.sum_nil, Int.cast_zero, add_zero]
          push_cast; constructor <;> linear_combination hn0
        · apply hit b (f - 3) hb (by omega)
          rw [hC2_f3 b hb, oddCircBlockC2_getElem_f3_ne hf hb6 hb7, hBf3]
          exact ⟨rfl, rfl⟩
    · rcases eq_or_ne p (f - 2) with rfl | hp2
      · have hBf2 := oddCircBlockB_getElem_f2 hf
        by_cases hbf5 : b ≤ f + 5
        · apply hit b (f - 2) hb (by omega)
          rw [hC2_f2 b hb, hC2_f3 b hb,
            oddCircBlockC2_getElem_f3_ne hf (by omega) (by omega),
            oddCircBlockC2_getElem_f2_le hf (by omega), hB_f2, hBf2]
          push_cast; constructor <;> ring
        · rcases eq_or_ne b (f + 6) with rfl | hb6
          · apply hit 0 0 (by omega) (by omega)
            rw [oddCircSum_blkC2_prefix_zmod hf 0 (by omega),
              oddCircBlockC2_getElem_0 hf, hB_f2, hBf2]
            simp only [List.take_zero, List.sum_nil, Int.cast_zero, add_zero, Int.cast_add,
              hf3_sum, ↓reduceIte]
            push_cast; constructor <;> linear_combination hn0
          · rcases eq_or_ne b (f + 7) with rfl | hb7
            · apply hit (f + 6) (f - 2) (by omega) (by omega)
              rw [hC2_f2 (f + 6) (by omega), hC2_f3 (f + 6) (by omega),
                oddCircBlockC2_getElem_f3_mem hf (.inl rfl),
                oddCircBlockC2_getElem_f2_le hf (by omega), hB_f2, hBf2, Int.cast_add, hf3_sum]
              push_cast; constructor <;> ring
            · rcases eq_or_ne b (f + 8) with rfl | hb8
              · apply hit (f + 7) (f - 2) (by omega) (by omega)
                rw [hC2_f2 (f + 7) (by omega), hC2_f3 (f + 7) (by omega),
                  oddCircBlockC2_getElem_f3_mem hf (.inr rfl),
                  oddCircBlockC2_getElem_f2_le hf (by omega), hB_f2, hBf2, Int.cast_add, hf3_sum]
                push_cast; constructor <;> ring
              · have hb9 : f + 9 ≤ b := by omega
                apply hit (b - 3) (f - 1) (by omega) (by omega)
                rw [hC2_f1 (b - 3) (by omega), hC2_f2 (b - 3) (by omega),
                  hC2_f3 (b - 3) (by omega), oddCircBlockC2_getElem_f3 hf,
                  oddCircBlockC2_getElem_f2 hf, oddCircBlockC2_getElem_f1 hf, hB_f2, hBf2]
                simp only [show ¬ (b - 3 ≤ f + 5) by omega,
                  show b - 3 ≤ 2 * f - 1 by omega, ↓reduceIte]
                have hb3_cast : ((b - 3 + f + 1 : ℕ) : ZMod (2 * f + 3)) =
                    ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) - 3 := by
                  push_cast [Nat.cast_sub (by omega : 3 ≤ b)]; ring
                rw [hb3_cast]
                by_cases hb3_le : b - 3 ≤ f + 7
                · have hb3_67 : b - 3 = f + 6 ∨ b - 3 = f + 7 := by omega
                  simp only [hb3_67, hb3_le, ↓reduceIte]
                  push_cast; constructor <;> ring
                · have hb3_n67 : ¬ (b - 3 = f + 6 ∨ b - 3 = f + 7) := by omega
                  simp only [hb3_n67, hb3_le, ↓reduceIte]
                  push_cast; constructor <;> ring
      · have hpf' : p = f - 1 := by omega
        subst hpf'
        have hBf1 := oddCircBlockB_getElem_f1 hf
        by_cases hbf5 : b ≤ f + 5
        · apply hit b (f - 1) hb (by omega)
          rw [hC2_f1 b hb, hC2_f2 b hb, hC2_f3 b hb, oddCircBlockC2_getElem_f3 hf,
            oddCircBlockC2_getElem_f2 hf, oddCircBlockC2_getElem_f1 hf, hB_f1, hBf1]
          simp only [show ¬ (b = f + 6 ∨ b = f + 7) by omega,
            show b ≤ f + 7 by omega, hbf5, ↓reduceIte]
          push_cast; constructor <;> ring
        · by_cases hb2f : b ≤ 2 * f
          · apply hit (b + 2) (f - 2) (by omega) (by omega)
            rw [hC2_f2 (b + 2) (by omega), hC2_f3 (b + 2) (by omega),
              oddCircBlockC2_getElem_f3_ne hf (by omega) (by omega),
              oddCircBlockC2_getElem_f2_gt hf (by omega), hB_f1, hBf1]
            push_cast; constructor <;> ring
          · rcases eq_or_ne b (2 * f + 1) with rfl | hb1
            · apply hit (2 * f) (f - 1) (by omega) (by omega)
              rw [hC2_f1 (2 * f) (by omega), hC2_f2 (2 * f) (by omega),
                hC2_f3 (2 * f) (by omega),
                oddCircBlockC2_getElem_f3_ne hf (by omega) (by omega),
                oddCircBlockC2_getElem_f2_gt hf (by omega),
                oddCircBlockC2_getElem_f1_hi hf (by omega) (by omega), hB_f1, hBf1]
              push_cast; constructor <;> ring
            · have hb2 : b = 2 * f + 2 := by omega
              subst hb2
              apply hit (2 * f + 1) (f - 1) (by omega) (by omega)
              rw [hC2_f1 (2 * f + 1) (by omega), hC2_f2 (2 * f + 1) (by omega),
                hC2_f3 (2 * f + 1) (by omega),
                oddCircBlockC2_getElem_f3_ne hf (by omega) (by omega),
                oddCircBlockC2_getElem_f2_gt hf (by omega),
                oddCircBlockC2_getElem_f1_hi hf (by omega) (by omega), hB_f1, hBf1]
              push_cast; constructor <;> ring

private lemma oddCircC2_edge_eq {f b' p' : ℕ} (hf : 10 ≤ f)
    (hb' : b' < 2 * f + 3) (hp' : p' < f) :
    (oddCircC2 hf).edges[b' * f + p']'(by
        rw [Walk.length_edges, oddCircC2_length hf]; exact mul_add_lt_mul hb' hp') =
      s((((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
          (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)),
        (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
          (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) +
          ((oddCircBlockC2 f b')[p']'(by
            rw [oddCircBlockC2_length hf]; exact hp') : ZMod (2 * f + 3))) := by
  have hlt2 : b' * f + p' <
      (walkFromSteps 0 (oddCircSteps2 f) (oddCircSteps2_adj hf)).edges.length := by
    rw [Walk.length_edges, walkFromSteps_length, oddCircSteps2_length hf]
    exact mul_add_lt_mul hb' hp'
  have hge := walkFromSteps_getElem_edges 0 (oddCircSteps2 f) (oddCircSteps2_adj hf)
    (b' * f + p') hlt2
  have hget_c := list_getElem_congr_odd (oddCircC2_edges hf) (b' * f + p')
    (by rw [Walk.length_edges, oddCircC2_length hf]; exact mul_add_lt_mul hb' hp') hlt2
  have htake2 : (((oddCircSteps2 f).take (b' * f + p')).sum : ZMod (2 * f + 3)) =
      (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
        (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) := by
    rw [oddCircSteps2_take hf hb' hp'.le, List.sum_append, Int.cast_add]
  have hstep2 :
      (oddCircSteps2 f)[b' * f + p']'(by
          rw [oddCircSteps2_length hf]; exact mul_add_lt_mul hb' hp') =
        (oddCircBlockC2 f b')[p']'(by rw [oddCircBlockC2_length hf]; exact hp') :=
    oddCircSteps2_getElem hf hb' hp'
  rw [hget_c, hge, zero_add, htake2, hstep2]

private def oddCircShiftIso (f : ℕ) :
    consecutiveCirculant (2 * f + 3) f ≃g consecutiveCirculant (2 * f + 3) f where
  toFun x := x + ((f + 1 : ℕ) : ZMod (2 * f + 3))
  invFun x := x - ((f + 1 : ℕ) : ZMod (2 * f + 3))
  left_inv x := add_sub_cancel_right x _
  right_inv x := sub_add_cancel x _
  map_rel_iff' := by intro a b; simp [consecutiveCirculant_adj]

private lemma oddCircShiftIso_toHom (f : ℕ) (x : ZMod (2 * f + 3)) :
    (oddCircShiftIso f).toHom x = x + ((f + 1 : ℕ) : ZMod (2 * f + 3)) := rfl

private lemma oddCircC2_all_hit {f b p : ℕ} (hf : 10 ≤ f) (hb : b < 2 * f + 3) (hp : p < f) :
    ∃ b' p' : ℕ, ∃ (_hb' : b' < 2 * f + 3) (hp' : p' < f),
      s(((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)),
        ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
          (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) +
          ((oddCircBlockB f)[p]'(by
            rw [oddCircBlockB_length (by omega)]; exact hp) : ZMod (2 * f + 3))) =
        s((((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
            (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)),
          (((List.range b').map (oddCircBlockC2 f)).flatten.sum : ZMod (2 * f + 3)) +
            (((oddCircBlockC2 f b').take p').sum : ZMod (2 * f + 3)) +
            ((oddCircBlockC2 f b')[p']'(by
              rw [oddCircBlockC2_length hf]; exact hp') : ZMod (2 * f + 3))) := by
  by_cases hp_mid : 1 ≤ p ∧ p ≤ f - 4
  · refine ⟨b, p, hb, hp, ?_⟩
    have hsd := oddCircC2_prefix_mid_diff hf hb hp_mid.1 (by omega)
    have hg2 := oddCircBlockC2_getElem (b := b) hf hp
    simp only [show p ≠ 0 by omega, hp_mid.2, ↓reduceIte] at hg2
    rw [hsd, hg2]
  · exact oddCircC2_end_hit hf hb hp hp_mid

private lemma oddCircC2_isEulerian {f : ℕ} (hf : 10 ≤ f) :
    (oddCircC2 hf).IsEulerian := by
  classical
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  have hcard : (consecutiveCirculant (2 * f + 3) f).edgeFinset.card = (2 * f + 3) * f :=
    consecutiveCirculant_edgeFinset_card (by omega)
  let σ := oddCircShiftIso f
  have hC₁star_eul : ((oddCircC1 hf).map σ.toHom).IsEulerian :=
    (oddCircC1_isEulerian hf).map_iso σ
  have hsub_star :
      (consecutiveCirculant (2 * f + 3) f).edgeFinset ⊆ (oddCircC2 hf).edges.toFinset := by
    intro e he
    have he_star : e ∈ ((oddCircC1 hf).map σ.toHom).edges :=
      hC₁star_eul.mem_edges_iff.mpr (mem_edgeFinset.mp he)
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp he_star
    have hidx_lt1 : idx < (oddCircC1 hf).edges.length := by
      simpa [Walk.edges_map] using hidx_lt
    have hidx_nf : idx < (2 * f + 3) * f := by
      simpa [Walk.length_edges, oddCircC1_length hf] using hidx_lt1
    obtain ⟨b, hb_def⟩ : ∃ b, b = idx / f := ⟨_, rfl⟩
    obtain ⟨p, hp_def⟩ : ∃ p, p = idx % f := ⟨_, rfl⟩
    have hdm := Nat.div_add_mod idx f
    have hidx_eq : idx = b * f + p := by
      rw [hb_def, hp_def]
      rw [Nat.mul_comm] at hdm
      omega
    have hb_lt : b < 2 * f + 3 := by
      rw [hb_def]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_nf)
    have hp_lt : p < f := by rw [hp_def]; exact Nat.mod_lt idx (by omega)
    have hC1s_edge : ((oddCircC1 hf).map σ.toHom).edges[idx]'hidx_lt =
        s(((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
            (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)),
          ((b + f + 1 : ℕ) : ZMod (2 * f + 3)) +
            (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) +
            ((oddCircBlockB f)[p]'(by
              rw [oddCircBlockB_length (by omega)]; exact hp_lt) : ZMod (2 * f + 3))) := by
      have hmap : ((oddCircC1 hf).map σ.toHom).edges =
          (oddCircC1 hf).edges.map (Sym2.map σ.toHom) := Walk.edges_map _ _
      have hgetm : ((oddCircC1 hf).map σ.toHom).edges[idx]'hidx_lt =
          Sym2.map σ.toHom ((oddCircC1 hf).edges[idx]'hidx_lt1) := by
        simp [hmap]
      have hlt1_w :
          idx < (walkFromSteps 0 (oddCircSteps1 f) (oddCircSteps1_adj hf)).edges.length := by
        rw [← oddCircC1_edges hf]; exact hidx_lt1
      have hge := walkFromSteps_getElem_edges 0 (oddCircSteps1 f) (oddCircSteps1_adj hf) idx hlt1_w
      have hget_c := list_getElem_congr_odd (oddCircC1_edges hf) idx hidx_lt1 hlt1_w
      have htake1 : (((oddCircSteps1 f).take idx).sum : ZMod (2 * f + 3)) =
          (b : ZMod (2 * f + 3)) + (((oddCircBlockB f).take p).sum : ZMod (2 * f + 3)) := by
        rw [hidx_eq, oddCircSteps1_take hf hb_lt hp_lt.le, List.sum_append, Int.cast_add,
          oddCircSum_blockB_prefix_zmod hf b]
      have hstep1 : (oddCircSteps1 f)[idx]'(by rw [oddCircSteps1_length hf]; exact hidx_nf) =
          (oddCircBlockB f)[p]'(by rw [oddCircBlockB_length (by omega)]; exact hp_lt) := by
        have hcon : (oddCircSteps1 f)[idx]'(by rw [oddCircSteps1_length hf]; exact hidx_nf) =
            (oddCircSteps1 f)[b * f + p]'(by
              rw [oddCircSteps1_length hf]; exact mul_add_lt_mul hb_lt hp_lt) := by
          congr 1
        rw [hcon]
        exact oddCircSteps1_getElem hf hb_lt hp_lt
      rw [hgetm, hget_c, hge, zero_add, htake1, hstep1, Sym2.map_mk]
      dsimp only [σ]
      rw [oddCircShiftIso_toHom, oddCircShiftIso_toHom]
      push_cast
      congr 1 <;> ring
    obtain ⟨b', p', hb', hp', heq⟩ := oddCircC2_all_hit hf hb_lt hp_lt
    rw [hC1s_edge, heq, ← oddCircC2_edge_eq hf hb' hp']
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hnd : (oddCircC2 hf).edges.Nodup := by
    have hcard_le : (oddCircC2 hf).edges.length ≤ (oddCircC2 hf).edges.dedup.length := by
      rw [(oddCircC2 hf).length_edges, oddCircC2_length hf, ← hcard]
      refine (Finset.card_le_card hsub_star).trans ?_
      rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    have hdedup := (List.dedup_sublist (oddCircC2 hf).edges).eq_of_length
      (Nat.le_antisymm (List.dedup_sublist _).length_le hcard_le)
    rw [← hdedup]
    exact List.nodup_dedup _
  exact (⟨hnd⟩ : (oddCircC2 hf).IsTrail).isEulerian_of_forall_mem fun e he ↦
    List.mem_toFinset.mp (hsub_star (mem_edgeFinset.mpr he))

/-- General odd case (`n = 2 * f + 3 ≥ 23`, i.e., `10 ≤ f`) of Theorem `thm:oddncirc`. -/
theorem consecutiveCirculant_isDoublyEulerian_large {f : ℕ} (hf : 10 ≤ f)
    [instDec : DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj] :
    (consecutiveCirculant (2 * f + 3) f).IsDoublyEulerian :=
  @circulant_doubly_of_zero_odd (ZMod (2 * f + 3)) _ _ _ _ instDec
    (@consecutiveCirculant_isEulerianGraph f (by omega) instDec)
    ⟨oddCircC1 hf, oddCircC2 hf, oddCircC1_isEulerian hf, oddCircC2_isEulerian hf,
      oddCircC1_C2_avoiding hf⟩

end GeneralOddCirculant

section ThmOddNCirc

/-- For all `f ≥ 3` (`n = 2 * f + 3 ≥ 9`), `consecutiveCirculant (2 * f + 3) f` is doubly
Eulerian. -/
theorem consecutiveCirculant_isDoublyEulerian {f : ℕ} (hf : 3 ≤ f)
    [instDec : DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj] :
    (consecutiveCirculant (2 * f + 3) f).IsDoublyEulerian := by
  by_cases hle : f ≤ 9
  · exact consecutiveCirculant_isDoublyEulerian_small hf hle
  · exact consecutiveCirculant_isDoublyEulerian_large (by omega)

/-- For all odd `n = 2 * f + 3 ≥ 9` (`f ≥ 3`), `cycleComplementGraph (2 * f + 3)` (i.e. $K_n$
minus a Hamiltonian $n$-cycle) is doubly Eulerian. -/
theorem cycleComplementGraph_isDoublyEulerian {f : ℕ} (hf : 3 ≤ f) :
    (cycleComplementGraph (2 * f + 3)).IsDoublyEulerian := by
  classical
  have hiso := cycleComplementGraph_iso_consecutiveCirculant (f := f) (by omega)
  exact hiso.isDoublyEulerian_iff.mpr (consecutiveCirculant_isDoublyEulerian hf)

/-- **Theorem `thm:oddncirc`** (`arXiv:2304.11021`, Section 2): for every odd `n ≥ 9`, there exists
an `(n - 3)`-regular doubly Eulerian circulant graph of order `n`, and it is edge-maximal among
all doubly Eulerian graphs of order `n`. -/
theorem thm_oddncirc (n : ℕ) (hn9 : 9 ≤ n) (hodd : Odd n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsRegularOfDegree (n - 3) ∧ G.IsDoublyEulerian ∧
        ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
          Fintype.card W = n → H.IsDoublyEulerian → H.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨k, rfl⟩ := hodd
  let f := k - 1
  have hf3 : 3 ≤ f := by dsimp [f]; omega
  have hneq : 2 * k + 1 = 2 * f + 3 := by dsimp [f]; omega
  rw [hneq]
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  let instG : DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj := Classical.decRel _
  refine ⟨ZMod (2 * f + 3), inferInstance, inferInstance, consecutiveCirculant (2 * f + 3) f,
    instG, ZMod.card _, ?_, @consecutiveCirculant_isDoublyEulerian f hf3 instG, ?_⟩
  · simpa [show 2 * f + 3 - 3 = 2 * f by omega] using
      @consecutiveCirculant_isRegularOfDegree f (by omega) instG
  · intro W _ _ H _ hcardW hH
    have hoddW : Odd (Fintype.card W) := ⟨f + 1, by rw [hcardW]; ring⟩
    have h3W : 3 ≤ Fintype.card W := by omega
    have hbound := two_mul_card_edgeFinset_le_of_isDoublyEulerian_of_odd hH hoddW h3W
    have hcardG := @consecutiveCirculant_edgeFinset_card f (by omega) instG
    rw [hcardW, show 2 * f + 3 - 3 = 2 * f by omega] at hbound
    rw [hcardG]
    nlinarith

end ThmOddNCirc

end Papers.arxiv_2304_11021
