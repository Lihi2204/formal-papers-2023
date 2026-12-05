module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.FanChains
public import Papers.arxiv_2310_00557.FangZhaiFormula

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_00557.EdgeGluing
import Papers.arxiv_2310_00557.OuterplanarEquiv

/-!
# Extremal Outerplanar Cycle-Free Constructions and Errata Counterexamples

This module constructs the cycle-free outerplanar extremal families, establishes the general
Fang–Zhai lower bound on `outerplanarTuranNumber n (cycleGraph k)`, and proves genuine-carrier
counterexamples to the two display-formula errata for
Ervin Győri, Guilherme Zeus Dantas e Moura, and Runtian Zhou,
*"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard Lean axioms:

1. **Extremal sequence and general lower bound**: `baseExtremalGraph`, `extremalGadget`,
   `extremalSeqGraph`, explicit `k = 5` counts, sharpness lower bound for
   `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`, and `fangZhaiFormula_le_outerplanarTuranNumber` for all
   `2 ≤ n` and `3 ≤ k` (using the fan-chain and edge-gluing primitives from
   `Papers.arxiv_2310_00557.FanChains` and `Papers.arxiv_2310_00557.EdgeGluing`).
2. **Genuine-carrier source discrepancy witnesses**: `printedFangZhaiFormulaInt` and concrete graph
   counterexamples to both branches of the printed introductory display formula and to the index
   shift in the inductive vertex/edge display equations.

## Source correspondence

- `outerplanarck.tex`, lines 74–76,
  lines 86–90, and lines 356–442 (Section 4 and Figure 4 `\label{f4}`).

## Formalization Notes

- `outerplanarck.tex`, line 75: printed `- 2 ⌊λ / k⌋` in place of
  `+ 2 ⌊λ / k⌋` (witnessed by `counterexample_printed_theorem_one_div_branch` and
  `counterexample_printed_theorem_one_nondiv_branch`).
- `outerplanarck.tex`, lines 434–435: printed `m + 1` in place of
  `m` in the intermediate vertex/edge formulas for `G_m` (witnessed by
  `counterexample_section4_index_shift_zero`).
-/

public section

namespace Papers.arxiv_2310_00557

open Function Set SimpleGraph

/-! ### 1. Base graph `G_0`, `(k + 1)`-gon gadget `H`, sequence `G_m`, and lower bounds -/

/-- Base extremal outerplanar graph `G_0` on `k - 1` vertices (`fanGraph (k - 1)`). -/
def baseExtremalGraph (k : ℕ) : SimpleGraph (Fin (k - 1)) :=
  fanGraph (k - 1)

/-- Unapplied unfolding of `baseExtremalGraph`. -/
theorem baseExtremalGraph_def : baseExtremalGraph = fun k ↦ fanGraph (k - 1) := by rfl

/-- `baseExtremalGraph k` has non-crossing edges. -/
theorem hasNoncrossingEdges_baseExtremalGraph (k : ℕ) :
    (baseExtremalGraph k).HasNoncrossingEdges :=
  hasNoncrossingEdges_fanGraph (k - 1)

/-- `baseExtremalGraph k` is outerplanar and admits an outerplanar plane drawing in `ℂ`. -/
theorem isOuterplanar_baseExtremalGraph (k : ℕ) :
    (baseExtremalGraph k).IsOuterplanar ∧
      ∃ (ν : Fin (k - 1) → ℂ)
        (γ : ∀ ⦃u v : Fin (k - 1)⦄, (baseExtremalGraph k).Adj u v → _root_.Path (ν u) (ν v)),
        IsOuterplanarDrawing (baseExtremalGraph k) ν γ :=
  ⟨isOuterplanar_fanGraph (k - 1),
    HasNoncrossingEdges.exists_isOuterplanarDrawing (hasNoncrossingEdges_baseExtremalGraph k)⟩

/-- For `3 ≤ k`, `baseExtremalGraph k` has `2 * k - 5` edges and is `C_k`-free. -/
theorem ncard_edgeSet_and_free_baseExtremalGraph {k : ℕ} (hk : 3 ≤ k) :
    (baseExtremalGraph k).edgeSet.ncard = 2 * k - 5 ∧
      (cycleGraph k).Free (baseExtremalGraph k) := by
  refine ⟨?_, cycleGraph_free_fanGraph hk le_rfl⟩
  dsimp only [baseExtremalGraph]; rw [ncard_edgeSet_fanGraph (by omega)]; omega

private lemma gadget_size_eq {k : ℕ} (hk : 3 ≤ k) :
    1 + (∑ _i : Fin (k - 1 + 1), (k - 1 - 1)) = k ^ 2 - 2 * k + 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [show d + 3 - 1 + 1 = d + 3 by omega, show d + 3 - 1 - 1 = d + 1 by omega]
  have : (d + 3) ^ 2 + 1 = (1 + (d + 3) * (d + 1)) + 2 * (d + 3) := by ring
  omega

private lemma extremalGadget_size_ge_four {k : ℕ} (hk : 3 ≤ k) :
    4 ≤ k ^ 2 - 2 * k + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have : (d + 3) ^ 2 + 1 = (d ^ 2 + 4 * d + 4) + 2 * (d + 3) := by ring
  omega

/-- Inductive `(k + 1)`-gon outerplanar gadget `H` on `k ^ 2 - 2 * k + 1` vertices obtained by
attaching `k` copies of `fanGraph (k - 1)` along `k` edges of a `(k + 1)`-cycle (`3 ≤ k`). -/
def extremalGadget (k : ℕ) : SimpleGraph (Fin (k ^ 2 - 2 * k + 1)) :=
  if hk : 3 ≤ k then
    let s : Fin (k - 1 + 1) → ℕ := fun _ ↦ k - 1
    have hs : ∀ i, 2 ≤ s i := fun _ ↦ by dsimp [s]; omega
    have hN3 : 3 ≤ 1 + ∑ i, (s i - 1) := by
      rw [gadget_size_eq hk]; have := extremalGadget_size_ge_four hk; omega
    graphCast (gadget_size_eq hk) (addOuterEdge hN3 (fanChainAux (k - 1) s hs))
  else ⊥

private lemma extremalGadget_internal_props {k : ℕ} (hk : 3 ≤ k) :
    have _hN := extremalGadget_size_ge_four hk
    (extremalGadget k).HasNoncrossingEdges ∧
      (extremalGadget k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      (extremalGadget k).Adj ⟨0, by omega⟩ ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩ ∧
      (extremalGadget k).edgeSet.ncard = 2 * k ^ 2 - 5 * k + 1 ∧
      (cycleGraph k).Free (extremalGadget k) ∧
      (∀ w : (extremalGadget k).Walk ⟨0, by omega⟩ ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩,
        s(⟨0, by omega⟩, ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩) ∉ w.edges → k ≤ w.length) := by
  intro _hN
  let s : Fin (k - 1 + 1) → ℕ := fun _ ↦ k - 1
  have hs : ∀ i, 2 ≤ s i := fun _ ↦ by dsimp [s]; omega
  have hub : ∀ i, s i ≤ k - 1 := fun _ ↦ le_rfl
  have heq : 1 + ∑ i, (s i - 1) = k ^ 2 - 2 * k + 1 := gadget_size_eq hk
  have hN3 : 3 ≤ 1 + ∑ i, (s i - 1) := by omega
  obtain ⟨hnc, hadj01, hcard, hfree, _⟩ := fanChainAux_props hk (k - 1) s hs hub
  have hwalk_len : ∀ w : (fanChainAux (k - 1) s hs).Walk
      ⟨0, by omega⟩ ⟨1 + (∑ i, (s i - 1)) - 1, by omega⟩, k ≤ w.length := fun w ↦ by
    have := fanChainAux_walk_length hk s hs hub w; omega
  have hnadj : ¬ (fanChainAux (k - 1) s hs).Adj
      ⟨0, by omega⟩ ⟨1 + (∑ i, (s i - 1)) - 1, by omega⟩ := fun hadj ↦ by
    have h1 : (Walk.cons hadj .nil).length = 1 := rfl
    have := hwalk_len (Walk.cons hadj .nil)
    omega
  have hg_def : extremalGadget k =
      graphCast heq (addOuterEdge hN3 (fanChainAux (k - 1) s hs)) := by
    simp only [extremalGadget, hk, ↓reduceDIte]
    rfl
  rw [hg_def]
  refine ⟨graphCast_hasNoncrossingEdges heq (addOuterEdge_hasNoncrossingEdges hN3 hnc),
    graphCast_adj_mk heq (by omega) (by omega) (addOuterEdge_adj_zero_one hN3 hadj01),
    ?_, ?_,
    graphCast_cycleGraph_free hk heq (addOuterEdge_cycleGraph_free hk hN3 hfree hwalk_len), ?_⟩
  · have hadj_last := graphCast_adj_mk heq (by omega) (by omega)
      (addOuterEdge_adj_zero_last hN3 (fanChainAux (k - 1) s hs))
    have h0 : (⟨0, heq ▸ (by omega : 0 < 1 + ∑ i, (s i - 1))⟩ :
        Fin (k ^ 2 - 2 * k + 1)) = ⟨0, by omega⟩ := rfl
    have hlast : (⟨1 + ∑ i, (s i - 1) - 1,
        heq ▸ (by omega : 1 + ∑ i, (s i - 1) - 1 < 1 + ∑ i, (s i - 1))⟩ :
        Fin (k ^ 2 - 2 * k + 1)) = ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩ :=
      Fin.ext (by change 1 + ∑ i, (s i - 1) - 1 = k ^ 2 - 2 * k + 1 - 1; omega)
    rwa [h0, hlast] at hadj_last
  · rw [graphCast_ncard_edgeSet, addOuterEdge_ncard_edgeSet hN3 hnadj, hcard]
    simp only [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [show d + 3 - 1 + 1 = d + 3 by omega, show 2 * (d + 3 - 1) - 3 = 2 * d + 1 by omega]
    have : 2 * (d + 3) ^ 2 + 1 = ((d + 3) * (2 * d + 1) + 1) + 5 * (d + 3) := by ring
    omega
  · intro w havoid
    let f := (Fin.castOrderIso heq).toOrderEmbedding.toEmbedding
    let u₀ : Fin (1 + ∑ i, (s i - 1)) := ⟨0, by omega⟩
    let v₀ : Fin (1 + ∑ i, (s i - 1)) := ⟨1 + (∑ i, (s i - 1)) - 1, by omega⟩
    have hf0 : u₀.val = (⟨0, by omega⟩ : Fin (k ^ 2 - 2 * k + 1)).val := rfl
    have hfl : v₀.val = (⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩ : Fin (k ^ 2 - 2 * k + 1)).val := by
      change 1 + (∑ i, (s i - 1)) - 1 = k ^ 2 - 2 * k + 1 - 1
      omega
    obtain ⟨w', hw'_len, hw'_edges⟩ := graphCast_walk_pullback heq hf0 hfl w
    have hw'_avoid : s(u₀, v₀) ∉ w'.edges := by
      intro hm
      apply havoid
      have hmem : f.sym2Map s(u₀, v₀) ∈ w.edges := hw'_edges ▸ List.mem_map_of_mem hm
      have hf0' : f u₀ = ⟨0, by omega⟩ := rfl
      have hfl' : f v₀ = ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩ := Fin.ext hfl
      have hfeq : f.sym2Map s(u₀, v₀) =
          s(⟨0, by omega⟩, ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩) := by
        rw [show f.sym2Map s(u₀, v₀) = s(f u₀, f v₀) from rfl, hf0', hfl']
      exact hfeq ▸ hmem
    have hsub := addOuterEdge_edges_sub hN3 w' hw'_avoid
    have hlen := hwalk_len (w'.transfer _ hsub)
    rw [Walk.length_transfer, hw'_len] at hlen
    exact hlen

/-- Structural properties of `extremalGadget k` (`3 ≤ k`): non-crossing outerplanarity,
`2 * k ^ 2 - 5 * k + 1` edges, `C_k`-freeness, and length `≥ k` for every walk between the
gluing endpoints avoiding the direct boundary edge. -/
theorem extremalGadget_props {k : ℕ} (hk : 3 ≤ k) :
    (extremalGadget k).HasNoncrossingEdges ∧
      (extremalGadget k).IsOuterplanar ∧
      (∃ (ν : Fin (k ^ 2 - 2 * k + 1) → ℂ)
        (γ : ∀ ⦃u v : Fin (k ^ 2 - 2 * k + 1)⦄,
          (extremalGadget k).Adj u v → _root_.Path (ν u) (ν v)),
        IsOuterplanarDrawing (extremalGadget k) ν γ) ∧
      (extremalGadget k).edgeSet.ncard = 2 * k ^ 2 - 5 * k + 1 ∧
      (cycleGraph k).Free (extremalGadget k) ∧
      (∀ w : (extremalGadget k).Walk
          ⟨0, by have := extremalGadget_size_ge_four hk; omega⟩
          ⟨k ^ 2 - 2 * k + 1 - 1, by have := extremalGadget_size_ge_four hk; omega⟩,
        s(⟨0, by omega⟩, ⟨k ^ 2 - 2 * k + 1 - 1, by omega⟩) ∉ w.edges → k ≤ w.length) := by
  obtain ⟨hnc, _, _, hcard, hfree, hlong⟩ := extremalGadget_internal_props hk
  exact ⟨hnc, hnc.isOuterplanar, HasNoncrossingEdges.exists_isOuterplanarDrawing hnc,
    hcard, hfree, hlong⟩

/-- Vertex count `(k - 1) + m * (k ^ 2 - 2 * k - 1)` of the `m`-th extremal outerplanar graph
`G_m` (`0`-indexed). -/
def extremalSeqSize (k m : ℕ) : ℕ :=
  (k - 1) + m * (k ^ 2 - 2 * k - 1)

/-- Unapplied unfolding of `extremalSeqSize`. -/
theorem extremalSeqSize_def :
    extremalSeqSize = fun k m ↦ (k - 1) + m * (k ^ 2 - 2 * k - 1) := by rfl

/-- Pointwise evaluation of `extremalSeqSize`. -/
@[simp, grind =]
theorem extremalSeqSize_apply (k m : ℕ) :
    extremalSeqSize k m = (k - 1) + m * (k ^ 2 - 2 * k - 1) := by rfl

private lemma extremalSeqSize_step {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    extremalSeqSize k m + (k ^ 2 - 2 * k + 1) - 2 = extremalSeqSize k (m + 1) := by
  simp only [extremalSeqSize_apply]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have h1 : (d + 3) ^ 2 - 2 * (d + 3) + 1 = d ^ 2 + 4 * d + 4 := by
    have : (d + 3) ^ 2 + 1 = (d ^ 2 + 4 * d + 4) + 2 * (d + 3) := by ring
    omega
  have h2 : (d + 3) ^ 2 - 2 * (d + 3) - 1 = d ^ 2 + 4 * d + 2 := by
    have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
    omega
  rw [h1, h2]
  have : (m + 1) * (d ^ 2 + 4 * d + 2) = m * (d ^ 2 + 4 * d + 2) + (d ^ 2 + 4 * d + 2) := by ring
  omega

/-- Inductive extremal `C_k`-free outerplanar sequence `G_m` (`0`-indexed): `G_0` is
`baseExtremalGraph k`, and `G_{m + 1}` glues `extremalGadget k` along a boundary edge of `G_m`. -/
def extremalSeqGraph (k : ℕ) : (m : ℕ) → SimpleGraph (Fin (extremalSeqSize k m))
  | 0 => graphCast (by simp) (baseExtremalGraph k)
  | m + 1 =>
      if hk : 3 ≤ k then
        graphCast (extremalSeqSize_step hk m)
          (edgeGlue (by simp; omega) (by have := extremalGadget_size_ge_four hk; omega)
            (extremalSeqGraph k m) (extremalGadget k))
      else ⊥

private lemma extremalSeqGraph_internal {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    have _hm2 : 2 ≤ extremalSeqSize k m := by simp; omega
    (extremalSeqGraph k m).HasNoncrossingEdges ∧
      (extremalSeqGraph k m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      (extremalSeqGraph k m).edgeSet.ncard = (2 * k - 5) * (1 + m * k) ∧
      (cycleGraph k).Free (extremalSeqGraph k m) := by
  induction m with
  | zero =>
      intro _
      have heq : k - 1 = extremalSeqSize k 0 := by simp
      obtain ⟨hcard, hfree⟩ := ncard_edgeSet_and_free_baseExtremalGraph hk
      refine ⟨graphCast_hasNoncrossingEdges heq (hasNoncrossingEdges_baseExtremalGraph k),
        graphCast_adj_mk heq (by omega) (by omega) (fanGraph_adj_zero_one (by omega)), ?_,
        graphCast_cycleGraph_free hk heq hfree⟩
      dsimp only [extremalSeqGraph]; rw [graphCast_ncard_edgeSet, hcard]; simp
  | succ m ih =>
      intro _
      have hm2 : 2 ≤ extremalSeqSize k m := by simp; omega
      obtain ⟨hnc_m, hadj_m, hcard_m, hfree_m⟩ := ih
      obtain ⟨hnc_H, hadj01_H, hadj0last_H, hcard_H, hfree_H, hlong_H⟩ :=
        extremalGadget_internal_props hk
      have hH4 := extremalGadget_size_ge_four hk
      have hstep := extremalSeqSize_step hk m
      have hdef : extremalSeqGraph k (m + 1) = graphCast hstep
          (edgeGlue hm2 (by omega) (extremalSeqGraph k m) (extremalGadget k)) := by
        simp only [extremalSeqGraph, hk, ↓reduceDIte]
      rw [hdef]
      refine ⟨graphCast_hasNoncrossingEdges hstep
          (edgeGlue_hasNoncrossingEdges hm2 (by omega) hnc_m hnc_H),
        graphCast_adj_mk hstep (by omega) (by omega)
          (edgeGlue_adj_zero_one hm2 (by omega) _ hadj01_H),
        ?_,
        graphCast_cycleGraph_free hk hstep
          (edgeGlue_cycleGraph_free hk hm2 (by omega) hadj_m hadj0last_H hfree_m hfree_H hlong_H)⟩
      rw [graphCast_ncard_edgeSet, edgeGlue_ncard_edgeSet hm2 (by omega) hadj_m hadj0last_H,
        hcard_m, hcard_H]
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
      have hH_sub : 2 * (d + 3) ^ 2 - 5 * (d + 3) + 1 = (2 * d + 1) * (d + 3) + 1 := by
        have : 2 * (d + 3) ^ 2 + 1 = ((2 * d + 1) * (d + 3) + 1) + 5 * (d + 3) := by ring
        omega
      rw [show 2 * (d + 3) - 5 = 2 * d + 1 by omega, hH_sub]
      have : (2 * d + 1) * (1 + m * (d + 3)) + ((2 * d + 1) * (d + 3) + 1) =
          (2 * d + 1) * (1 + (m + 1) * (d + 3)) + 1 := by ring
      omega

/-- Exact vertex count, edge count, outerplanarity, plane-drawing existence, and `C_k`-freeness of
`extremalSeqGraph k m` for all `3 ≤ k` and `m : ℕ`. -/
theorem extremalSeqGraph_props {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    Nat.card (Fin (extremalSeqSize k m)) = (k - 1) + m * (k ^ 2 - 2 * k - 1) ∧
      (extremalSeqGraph k m).edgeSet.ncard = (2 * k - 5) * (1 + m * k) ∧
      (extremalSeqGraph k m).edgeSet.ncard =
        (2 * k - 5) * (k * extremalSeqSize k m - k - 1) / (k ^ 2 - 2 * k - 1) ∧
      (extremalSeqGraph k m).IsOuterplanar ∧
      (∃ (ν : Fin (extremalSeqSize k m) → ℂ)
        (γ : ∀ ⦃u v : Fin (extremalSeqSize k m)⦄,
          (extremalSeqGraph k m).Adj u v → _root_.Path (ν u) (ν v)),
        IsOuterplanarDrawing (extremalSeqGraph k m) ν γ) ∧
      (cycleGraph k).Free (extremalSeqGraph k m) := by
  obtain ⟨hnc, _, hcard, hfree⟩ := extremalSeqGraph_internal hk m
  have hn : 2 ≤ extremalSeqSize k m := by simp; omega
  have hmod : extremalSeqSize k m ≡ k - 1 [MOD k ^ 2 - 2 * k - 1] :=
    (modEq_sub_one_iff_exists_mul_period hn hk).mpr ⟨m, rfl⟩
  obtain ⟨_, hdiv⟩ := fangZhaiFormula_eq_sharp_bound_of_modEq hn hk hmod
  have hf_eq : ∀ j : ℕ, fangZhaiFormula (extremalSeqSize k j) k = (2 * k - 5) * (1 + j * k) := by
    intro j
    induction j with
    | zero =>
        simp only [extremalSeqSize_apply, zero_mul, add_zero, mul_one]
        rw [fangZhaiFormula_of_le le_rfl]; omega
    | succ j ih =>
        have hj2 : 2 ≤ extremalSeqSize k j := by simp; omega
        have hstep : extremalSeqSize k (j + 1) = extremalSeqSize k j + (k ^ 2 - 2 * k - 1) := by
          simp only [extremalSeqSize_apply]; ring
        rw [hstep, fangZhaiFormula_add_period hj2 hk, ih]; ring
  exact ⟨by simp, hcard, hcard.trans ((hf_eq m).symm.trans hdiv), hnc.isOuterplanar,
    HasNoncrossingEdges.exists_isOuterplanarDrawing hnc, hfree⟩

/-- Companion `m + 1` vertex and edge counts matching the `1`-shifted display formulas:
`extremalSeqGraph k (m + 1)` has `(k - 1) + (m + 1) * (k ^ 2 - 2 * k - 1)` vertices and
`(2 * k - 5) * (k + 1 + m * k)` edges. -/
theorem extremalSeqGraph_succ_counts {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    Nat.card (Fin (extremalSeqSize k (m + 1))) =
        (k - 1) + (m + 1) * (k ^ 2 - 2 * k - 1) ∧
      (extremalSeqGraph k (m + 1)).edgeSet.ncard = (2 * k - 5) * (k + 1 + m * k) := by
  obtain ⟨hv, he, _⟩ := extremalSeqGraph_props hk (m + 1)
  exact ⟨hv, he.trans (by congr 1; ring)⟩

/-- Explicit `k = 5` vertex and edge counts for `G_0` (`4, 5`), `H` (`16, 26`), `G_1` (`18, 30`),
and `G_2` (`32, 55`). -/
theorem figure_four_counts :
    Nat.card (Fin (extremalSeqSize 5 0)) = 4 ∧
      (extremalSeqGraph 5 0).edgeSet.ncard = 5 ∧
      Nat.card (Fin (5 ^ 2 - 2 * 5 + 1)) = 16 ∧
      (extremalGadget 5).edgeSet.ncard = 26 ∧
      Nat.card (Fin (extremalSeqSize 5 1)) = 18 ∧
      (extremalSeqGraph 5 1).edgeSet.ncard = 30 ∧
      Nat.card (Fin (extremalSeqSize 5 2)) = 32 ∧
      (extremalSeqGraph 5 2).edgeSet.ncard = 55 := by
  have hk : 3 ≤ 5 := by decide
  obtain ⟨hv0, he0, _⟩ := extremalSeqGraph_props hk 0
  obtain ⟨_, _, _, heH, _⟩ := extremalGadget_props hk
  obtain ⟨hv1, he1, _⟩ := extremalSeqGraph_props hk 1
  obtain ⟨hv2, he2, _⟩ := extremalSeqGraph_props hk 2
  exact ⟨hv0, he0, by simp, heH, hv1, he1, hv2, he2⟩

/-- Sharpness lower bound when `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`: there exists an `n`-vertex
`C_k`-free outerplanar graph attaining `(2 * k - 5) * (k * n - k - 1) / (k ^ 2 - 2 * k - 1)`
edges. -/
theorem sharp_bound_le_outerplanarTuranNumber_of_modEq {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]) :
    (2 * k - 5) * (k * n - k - 1) / (k ^ 2 - 2 * k - 1) ≤
      outerplanarTuranNumber n (cycleGraph k) := by
  obtain ⟨m, rfl⟩ := (modEq_sub_one_iff_exists_mul_period hn hk).mp hmod
  obtain ⟨hv, _, he_div, hO, _, hFree⟩ := extremalSeqGraph_props hk m
  rw [← extremalSeqSize_apply, ← he_div]
  exact le_outerplanarTuranNumber hv hO hFree

private lemma sum_two_mul_sub_three {ℓ : ℕ} (s : Fin ℓ → ℕ) (hs : ∀ i, 2 ≤ s i) :
    (∑ i : Fin ℓ, (2 * s i - 3)) + ℓ = 2 * ∑ i : Fin ℓ, (s i - 1) := by
  calc (∑ i : Fin ℓ, (2 * s i - 3)) + ℓ
      = ∑ i : Fin ℓ, ((2 * s i - 3) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
    _ = ∑ i : Fin ℓ, 2 * (s i - 1) := Finset.sum_congr rfl fun i _ ↦ by have := hs i; omega
    _ = 2 * ∑ i : Fin ℓ, (s i - 1) := (Finset.mul_sum ..).symm

private lemma exists_base_domain_graph {n₀ k : ℕ} (hk : 3 ≤ k) (hn₀ : 2 ≤ n₀)
    (hub : n₀ ≤ 1 + (k ^ 2 - 2 * k - 1)) :
    ∃ G₀ : SimpleGraph (Fin n₀),
      G₀.HasNoncrossingEdges ∧
        G₀.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        G₀.edgeSet.ncard = fangZhaiFormula n₀ k ∧
        (cycleGraph k).Free G₀ := by
  have hdef_mod := fangZhaiDeficiency_eq_mod_period hn₀ hk
  have hltM : n₀ - 2 < k ^ 2 - 2 * k - 1 := by omega
  rw [Nat.div_eq_of_lt hltM, Nat.mod_eq_of_lt hltM, zero_mul, zero_add] at hdef_mod
  have hadd := fangZhaiFormula_add_fangZhaiDeficiency hn₀ hk
  by_cases hsub1 : n₀ - 1 ≤ (k - 1) * (k - 2)
  · set d := (n₀ - 2) / (k - 2)
    have hd_le : d ≤ k - 2 := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      rw [show (k - 2).succ = k - 1 by omega]
      omega
    have hf_eq : fangZhaiFormula n₀ k = 2 * n₀ - 3 - d := by
      rw [min_eq_left hd_le] at hdef_mod; omega
    let s : Fin (d + 1) → ℕ := fun i ↦ if i.val < d then k - 1 else (n₀ - 2) % (k - 2) + 2
    have hs : ∀ i, 2 ≤ s i := fun i ↦ by dsimp only [s]; split_ifs <;> omega
    have hs_ub : ∀ i, s i ≤ k - 1 := fun i ↦ by
      dsimp only [s]; split_ifs <;> [exact le_rfl;
        (have := Nat.mod_lt (n₀ - 2) (by omega : 0 < k - 2); omega)]
    have hsum_s : 1 + ∑ i : Fin (d + 1), (s i - 1) = n₀ := by
      rw [Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin d, (s i.castSucc - 1) = d * (k - 2) := by
        have : ∀ i : Fin d, s i.castSucc - 1 = k - 2 := fun i ↦ by
          dsimp only [s]; rw [Fin.val_castSucc, ite_eq_left_iff.mpr fun hc ↦ absurd i.isLt hc]
          omega
        simp [this]
      have hlast_s : s (Fin.last d) - 1 = (n₀ - 2) % (k - 2) + 1 := by
        dsimp only [s]; rw [ite_eq_right_iff.mpr (by simp)]; omega
      rw [hinit, hlast_s]
      have hdiv : (k - 2) * d + (n₀ - 2) % (k - 2) = n₀ - 2 := Nat.div_add_mod (n₀ - 2) (k - 2)
      have hcomm : (k - 2) * d = d * (k - 2) := mul_comm _ _
      omega
    have hsum_edges : (∑ i : Fin (d + 1), (2 * s i - 3)) = 2 * n₀ - 3 - d := by
      have := sum_two_mul_sub_three s hs; omega
    obtain ⟨hnc, hadj01, hcard, hfree, _⟩ := fanChainAux_props hk d s hs hs_ub
    exact ⟨graphCast hsum_s (fanChainAux d s hs),
      graphCast_hasNoncrossingEdges hsum_s hnc,
      graphCast_adj_mk hsum_s (by omega) (by omega) hadj01,
      (graphCast_ncard_edgeSet hsum_s _).trans (hcard.trans (hsum_edges.trans hf_eq.symm)),
      graphCast_cycleGraph_free hk hsum_s hfree⟩
  · have hd_ge : k - 2 ≤ (n₀ - 2) / (k - 2) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr
        (by have := Nat.mul_le_mul_right (k - 2) (by omega : k - 2 ≤ k - 1); omega)
    have hf_eq : fangZhaiFormula n₀ k = 2 * n₀ - 3 - (k - 2) := by
      rw [min_eq_right hd_ge] at hdef_mod; omega
    set b := (n₀ - 1) - (k - 1) * (k - 2)
    have hb_bounds : 1 ≤ b ∧ b + 1 ≤ k - 1 := by
      refine ⟨by omega, ?_⟩
      change (n₀ - 1) - (k - 1) * (k - 2) + 1 ≤ k - 1
      obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 3 := ⟨k - 3, by omega⟩
      have hM_val : (k₀ + 3) ^ 2 - 2 * (k₀ + 3) - 1 = (k₀ + 2) * (k₀ + 1) + k₀ := by
        have : (k₀ + 3) ^ 2 = ((k₀ + 2) * (k₀ + 1) + k₀) + 2 * (k₀ + 3) + 1 := by ring
        omega
      rw [hM_val] at hub
      rw [show k₀ + 3 - 1 = k₀ + 2 by omega, show k₀ + 3 - 2 = k₀ + 1 by omega]
      omega
    let s : Fin (k - 1 + 1) → ℕ := fun i ↦ if i.val < k - 1 then k - 1 else b + 1
    have hs : ∀ i, 2 ≤ s i := fun i ↦ by dsimp only [s]; split_ifs <;> omega
    have hs_ub : ∀ i, s i ≤ k - 1 := fun i ↦ by dsimp only [s]; split_ifs <;> omega
    have hsum_s : 1 + ∑ i : Fin (k - 1 + 1), (s i - 1) = n₀ := by
      rw [Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin (k - 1), (s i.castSucc - 1) = (k - 1) * (k - 2) := by
        have : ∀ i : Fin (k - 1), s i.castSucc - 1 = k - 2 := fun i ↦ by
          dsimp only [s]; rw [Fin.val_castSucc, ite_eq_left_iff.mpr fun hc ↦ absurd i.isLt hc]
          omega
        simp [this]
      have hlast_s : s (Fin.last (k - 1)) - 1 = b := by
        dsimp only [s]; rw [ite_eq_right_iff.mpr (by simp)]; omega
      rw [hinit, hlast_s]
      have hb_def : b = (n₀ - 1) - (k - 1) * (k - 2) := rfl
      omega
    have hN3 : 3 ≤ 1 + ∑ i, (s i - 1) := by
      have : 2 ≤ (k - 1) * (k - 2) :=
        Nat.mul_le_mul (by omega : 2 ≤ k - 1) (by omega : 1 ≤ k - 2)
      omega
    obtain ⟨hnc_c, hadj_c, hcard_c, hfree_c, _⟩ := fanChainAux_props hk (k - 1) s hs hs_ub
    have hwalk_c : ∀ w : (fanChainAux (k - 1) s hs).Walk
        ⟨0, by omega⟩ ⟨1 + (∑ i, (s i - 1)) - 1, by omega⟩, k ≤ w.length := fun w ↦ by
      have := fanChainAux_walk_length hk s hs hs_ub w; omega
    have hnadj_c : ¬ (fanChainAux (k - 1) s hs).Adj
        ⟨0, by omega⟩ ⟨1 + (∑ i, (s i - 1)) - 1, by omega⟩ := fun hadj ↦ by
      have h1 : (Walk.cons hadj .nil).length = 1 := rfl
      have := hwalk_c (Walk.cons hadj .nil); omega
    have hcard_outer :
        (addOuterEdge hN3 (fanChainAux (k - 1) s hs)).edgeSet.ncard = fangZhaiFormula n₀ k := by
      rw [addOuterEdge_ncard_edgeSet hN3 hnadj_c, hcard_c]
      have := sum_two_mul_sub_three s hs; omega
    exact ⟨graphCast hsum_s (addOuterEdge hN3 (fanChainAux (k - 1) s hs)),
      graphCast_hasNoncrossingEdges hsum_s (addOuterEdge_hasNoncrossingEdges hN3 hnc_c),
      graphCast_adj_mk hsum_s (by omega) (by omega) (addOuterEdge_adj_zero_one hN3 hadj_c),
      (graphCast_ncard_edgeSet hsum_s _).trans hcard_outer,
      graphCast_cycleGraph_free hk hsum_s
        (addOuterEdge_cycleGraph_free hk hN3 hfree_c hwalk_c)⟩

/-- **General Fang–Zhai lower bound**: for all `2 ≤ n` and `3 ≤ k`,
`fangZhaiFormula n k ≤ outerplanarTuranNumber n (cycleGraph k)`. -/
theorem fangZhaiFormula_le_outerplanarTuranNumber {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    fangZhaiFormula n k ≤ outerplanarTuranNumber n (cycleGraph k) := by
  suffices hex : ∃ G : SimpleGraph (Fin n),
      G.HasNoncrossingEdges ∧ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        G.edgeSet.ncard = fangZhaiFormula n k ∧ (cycleGraph k).Free G by
    obtain ⟨G, hnc, _, hcard, hfree⟩ := hex
    rw [← hcard]
    exact le_outerplanarTuranNumber (by simp) hnc.isOuterplanar hfree
  set M := k ^ 2 - 2 * k - 1
  have hM : 0 < M := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
    dsimp only [M]; omega
  set q := (n - 2) / M
  set n₀ := (n - 2) % M + 2
  have hn_decomp : n = n₀ + q * M := by
    have hdiv : M * q + (n - 2) % M = n - 2 := Nat.div_add_mod (n - 2) M
    have : M * q = q * M := mul_comm _ _
    dsimp only [n₀]; omega
  have hn₀_bounds : 2 ≤ n₀ ∧ n₀ ≤ 1 + M := by
    have := Nat.mod_lt (n - 2) hM; dsimp only [n₀]; omega
  suffices hstep_ind : ∀ j : ℕ, ∃ G : SimpleGraph (Fin (n₀ + j * M)),
      G.HasNoncrossingEdges ∧ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        G.edgeSet.ncard = fangZhaiFormula (n₀ + j * M) k ∧ (cycleGraph k).Free G by
    obtain ⟨G, hnc, hadj, hcard, hfree⟩ := hstep_ind q
    exact ⟨graphCast hn_decomp.symm G, graphCast_hasNoncrossingEdges hn_decomp.symm hnc,
      graphCast_adj_mk hn_decomp.symm (by omega) (by omega) hadj,
      (graphCast_ncard_edgeSet hn_decomp.symm G).trans (by rw [hcard, ← hn_decomp]),
      graphCast_cycleGraph_free hk hn_decomp.symm hfree⟩
  intro j
  induction j with
  | zero =>
      have heq0 : n₀ = n₀ + 0 * M := by simp
      obtain ⟨G₀, hnc, hadj, hcard, hfree⟩ :=
        exists_base_domain_graph hk hn₀_bounds.1 hn₀_bounds.2
      exact ⟨graphCast heq0 G₀, graphCast_hasNoncrossingEdges heq0 hnc,
        graphCast_adj_mk heq0 (by omega) (by omega) hadj,
        (graphCast_ncard_edgeSet heq0 G₀).trans (by simpa using hcard),
        graphCast_cycleGraph_free hk heq0 hfree⟩
  | succ j ih =>
      obtain ⟨G_j, hnc_j, hadj_j, hcard_j, hfree_j⟩ := ih
      obtain ⟨hnc_H, hadj01_H, hadj0last_H, hcard_H, hfree_H, hlong_H⟩ :=
        extremalGadget_internal_props hk
      have hH4 := extremalGadget_size_ge_four hk
      have hsize_step : (n₀ + j * M) + (k ^ 2 - 2 * k + 1) - 2 = n₀ + (j + 1) * M := by
        have hM_add : k ^ 2 - 2 * k + 1 = M + 2 := by
          dsimp only [M]
          obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
          have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
          omega
        have : (j + 1) * M = j * M + M := by ring
        omega
      refine ⟨graphCast hsize_step (edgeGlue (by omega) (by omega) G_j (extremalGadget k)),
        graphCast_hasNoncrossingEdges hsize_step
          (edgeGlue_hasNoncrossingEdges (by omega) (by omega) hnc_j hnc_H),
        graphCast_adj_mk hsize_step (by omega) (by omega)
          (edgeGlue_adj_zero_one (by omega) (by omega) _ hadj01_H),
        ?_,
        graphCast_cycleGraph_free hk hsize_step
          (edgeGlue_cycleGraph_free hk (by omega) (by omega) hadj_j hadj0last_H
            hfree_j hfree_H hlong_H)⟩
      rw [graphCast_ncard_edgeSet,
        edgeGlue_ncard_edgeSet (by omega) (by omega) hadj_j hadj0last_H,
        hcard_j, hcard_H, show n₀ + (j + 1) * M = (n₀ + j * M) + M by ring,
        fangZhaiFormula_add_period (by omega) hk]
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
      have hH_sub : 2 * (d + 3) ^ 2 - 5 * (d + 3) + 1 = (2 * d + 1) * (d + 3) + 1 := by
        have : 2 * (d + 3) ^ 2 + 1 = ((2 * d + 1) * (d + 3) + 1) + 5 * (d + 3) := by ring
        omega
      rw [show 2 * (d + 3) - 5 = 2 * d + 1 by omega, hH_sub]; omega

/-! ### 2. Genuine-carrier source discrepancy counterexamples -/

/-- Literally printed integer display formula with `- 2 * (lam / k)` in place of
`+ 2 * (lam / k)`. -/
def printedFangZhaiFormulaInt (n k : ℤ) : ℤ :=
  if n ≤ k - 1 then
    2 * n - 3
  else
    let lam := (k * n - 2 * k - 1) / (k ^ 2 - 2 * k - 1) + 1
    if k ∣ lam then
      2 * n - lam - 2 * (lam / k) - 3
    else
      2 * n - lam - 2 * (lam / k) - 2

/-- Unapplied unfolding of `printedFangZhaiFormulaInt`. -/
theorem printedFangZhaiFormulaInt_def :
    printedFangZhaiFormulaInt = fun n k ↦
      if n ≤ k - 1 then
        2 * n - 3
      else
        let lam := (k * n - 2 * k - 1) / (k ^ 2 - 2 * k - 1) + 1
        if k ∣ lam then
          2 * n - lam - 2 * (lam / k) - 3
        else
          2 * n - lam - 2 * (lam / k) - 2 := by rfl

/-- Genuine-carrier counterexample to the `k ∣ λ` branch of `printedFangZhaiFormulaInt` at
`k = 3`, `n = 4`: `3 ∣ λ`, `printedFangZhaiFormulaInt 4 3 = 0`, whereas `cycleGraph 4` is
outerplanar, `C_3`-free, and has `4` edges, so `outerplanarTuranNumber 4 (cycleGraph 3) ≠ 0`. -/
theorem counterexample_printed_theorem_one_div_branch :
    let lam : ℤ := (3 * 4 - 2 * 3 - 1) / (3 ^ 2 - 2 * 3 - 1) + 1
    (3 : ℤ) ∣ lam ∧
      printedFangZhaiFormulaInt 4 3 = 0 ∧
      (cycleGraph 4).IsOuterplanar ∧
      (cycleGraph 3).Free (cycleGraph 4) ∧
      (cycleGraph 4).edgeSet.ncard = 4 ∧
      (outerplanarTuranNumber 4 (cycleGraph 3) : ℤ) ≠ printedFangZhaiFormulaInt 4 3 := by
  have hO : (cycleGraph 4).IsOuterplanar := (hasNoncrossingEdges_cycleGraph 4).isOuterplanar
  have hFree : (cycleGraph 3).Free (cycleGraph 4) := by
    rintro ⟨f⟩
    have hpar : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → u.val % 2 ≠ v.val % 2 := by
      intro u v h; fin_cases u <;> fin_cases v <;> revert h <;> decide
    have p01 := hpar _ _ (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 0 1))
    have p12 := hpar _ _ (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 1 2))
    have p20 := hpar _ _ (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 2 0))
    omega
  have hcard : (cycleGraph 4).edgeSet.ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card' (cycleGraph 4).edgeSet]; decide
  have hle : 4 ≤ outerplanarTuranNumber 4 (cycleGraph 3) :=
    le_of_eq_of_le hcard.symm (le_outerplanarTuranNumber (by simp) hO hFree)
  have hprint : printedFangZhaiFormulaInt 4 3 = 0 := by decide
  refine ⟨by decide, hprint, hO, hFree, hcard, ?_⟩
  omega

/-- Genuine-carrier counterexample to the `¬ (k ∣ λ)` branch of `printedFangZhaiFormulaInt` at
`k = 4`, `n = 10`: `¬ (4 ∣ λ)`, `printedFangZhaiFormulaInt 10 4 = 11`, whereas
`extremalSeqGraph 4 1` is a `10`-vertex `C_4`-free outerplanar graph with `15` edges. -/
theorem counterexample_printed_theorem_one_nondiv_branch :
    let lam : ℤ := (4 * 10 - 2 * 4 - 1) / (4 ^ 2 - 2 * 4 - 1) + 1
    ¬ ((4 : ℤ) ∣ lam) ∧
      printedFangZhaiFormulaInt 10 4 = 11 ∧
      Nat.card (Fin (extremalSeqSize 4 1)) = 10 ∧
      (extremalSeqGraph 4 1).IsOuterplanar ∧
      (cycleGraph 4).Free (extremalSeqGraph 4 1) ∧
      (extremalSeqGraph 4 1).edgeSet.ncard = 15 ∧
      (outerplanarTuranNumber 10 (cycleGraph 4) : ℤ) ≠ printedFangZhaiFormulaInt 10 4 := by
  obtain ⟨hv, he, _, hO, _, hFree⟩ := extremalSeqGraph_props (by decide : 3 ≤ 4) 1
  have he15 : (extremalSeqGraph 4 1).edgeSet.ncard = 15 := by omega
  have hle : 15 ≤ outerplanarTuranNumber 10 (cycleGraph 4) := by
    rw [← he15]; exact le_outerplanarTuranNumber hv hO hFree
  have hprint : printedFangZhaiFormulaInt 10 4 = 11 := by decide
  refine ⟨by decide, hprint, hv, hO, hFree, he15, ?_⟩
  omega

/-- Genuine-carrier counterexample to the `m + 1` index shift at `k = 5`, `m = 0`:
`extremalSeqGraph 5 0` has `4` vertices and `5` edges rather than
`5 - 1 + (0 + 1) * (5 ^ 2 - 2 * 5 - 1) = 18` vertices and `(2 * 5 - 5) * (5 + 1 + 0 * 5) = 30`
edges. -/
theorem counterexample_section4_index_shift_zero :
    Nat.card (Fin (extremalSeqSize 5 0)) = 4 ∧
      (extremalSeqGraph 5 0).edgeSet.ncard = 5 ∧
      Nat.card (Fin (extremalSeqSize 5 0)) ≠ 5 - 1 + (0 + 1) * (5 ^ 2 - 2 * 5 - 1) ∧
      (extremalSeqGraph 5 0).edgeSet.ncard ≠ (2 * 5 - 5) * (5 + 1 + 0 * 5) := by
  obtain ⟨hv, he, _⟩ := extremalSeqGraph_props (by decide : 3 ≤ 5) 0
  refine ⟨hv, he, ?_, ?_⟩ <;> omega

end Papers.arxiv_2310_00557
