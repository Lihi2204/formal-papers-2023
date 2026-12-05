module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns
public import Papers.arxiv_2309_04813.UpperBound

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# $r$-Partite Matchings and Blow-Ups

Formalization of $r$-partite ordered hypergraph matchings, the blow-up construction
$\mathcal{H}[\mathcal{H}_r]$, inequality $\eqref{Lp}$ for maximum clique sizes, and the
integer-shift realization from Section 4 of Lisa Sauermann and Dmitrii Zakharov,
*A Sharp Ramsey Theorem for Ordered Hypergraph Matchings* (`arXiv:2309.04813`,
`journal_version.tex`, lines 464–561):

1. **$r$-partite ordered matchings (`IsRPartite`)**: an ordered $r$-uniform matching `H` on an
   arbitrary linear order `V` is $r$-partite if the `i`-th vertex of every edge precedes the
   `j`-th vertex of every edge for `i < j`; equivalence with
   `IsCompPartite H (Composition.ones r)` on `ℤ`, integer realization preserving `IsRPartite` and
   all `maxCliqueSize H P`, and `maxCliqueSize H P ≤ 1` outside
   `patternClass hr (Composition.ones r)`.
2. **Blow-up construction (`blowUpEdge`, `blowUp`)**: canonical lexicographic blow-up on
   `V ×ₗ W` (`Lex (V × W)`), exact size `H.size * Hr.size`, exact pairwise pattern formulas
   (`edgePairPattern_blowUp_snd` and `edgePairPattern_blowUp_fst`), and the submultiplicative
   clique bound `maxCliqueSize (blowUp H Hr) P ≤ maxCliqueSize H P * maxCliqueSize Hr P`.
3. **Integer-shift blow-up (`intBlowUpEdge`, `intBlowUp`)**: modeling `H` and `Hr` on `ℤ` with
   shift `N > y₁ - y₂` for all `y₁, y₂ ∈ Hr.vertexSet` (implied by `N > x_r - x_0`), strict
   monotone embedding preserving `maxCliqueSize`, and compiling counterexamples showing that the
   adjacent-interval hypothesis `N > x_i - x_{i-1}` alone is insufficient for disjointness,
   order isomorphism, and the blow-up clique inequality.

## Main declarations

- `IsRPartite`, `isRPartite_def`, `isRPartite_iff`, `IsRPartite.submatching`, `IsRPartite.map`,
  `IsRPartite.of_map`, `isRPartite_iff_isCompPartite_ones`, `IsRPartite.exists_int_realization`,
  `maxCliqueSize_map`, `maxCliqueSize_le_one_of_isRPartite`, `maxCliqueSize_eq_one_of_isRPartite`.
- `blowUpEdge`, `blowUpEdge_card`, `orderEmbOfFin_blowUpEdge`, `disjoint_blowUpEdge`, `blowUp`,
  `blowUp_size`, `mem_blowUp_edges`, `edgePairPattern_blowUp_snd`,
  `edgePairPattern_blowUp_fst`, `maxCliqueSize_blowUp_le`.
- `intBlowUpEdge`, `forall_sub_lt_of_hasPartiteThresholds`, `intBlowUp`, `intBlowUp_size`,
  `intBlowUp_maxCliqueSize_eq`, `blowUp_local_bound_not_disjoint`,
  `blowUp_local_bound_wrong_pattern`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 4 (lines 464, 487–491, 561): `IsRPartite`, `isRPartite_iff_isCompPartite_ones`,
  `maxCliqueSize_le_one_of_isRPartite`.
- Section 4 (Definition `\label{def-blow-up}`, lines 495–501, 545): `blowUp`, `blowUp_size`,
  `intBlowUp`, `intBlowUp_maxCliqueSize_eq`.
- Section 4 (`\eqref{Lp}`, lines 547–551): `edgePairPattern_blowUp_snd`,
  `edgePairPattern_blowUp_fst`, `maxCliqueSize_blowUp_le`.

## Formalization Notes

In `journal_version.tex`, Section 4, Definition 4.2
(`\label{def-blow-up}`, line 498) states $N > x_i - x_{i-1}$ for $i = 1, \dots, r$; the intended
global width condition is $N > x_r - x_0$ (verified in `forall_sub_lt_of_hasPartiteThresholds`,
`blowUp_local_bound_not_disjoint`, and `blowUp_local_bound_wrong_pattern`).
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### $r$-partite ordered matchings -/

section RPartite

private lemma orderEmbOfFin_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (φ : V ↪o W) (e : Finset V) (he : e.card = r) (he' : (e.map φ.toEmbedding).card = r)
    (i : Fin r) :
    (e.map φ.toEmbedding).orderEmbOfFin he' i = φ (e.orderEmbOfFin he i) := by
  have hfun : (fun k : Fin r ↦ φ (e.orderEmbOfFin he k)) =
      ((e.map φ.toEmbedding).orderEmbOfFin he' : Fin r → W) := by
    refine Finset.orderEmbOfFin_unique he' ?_ ?_
    · intro k
      exact Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem e he k, rfl⟩
    · intro a b hab
      exact φ.strictMono ((e.orderEmbOfFin he).strictMono hab)
  exact (congr_fun hfun i).symm

/-- An ordered $r$-uniform hypergraph matching `H` is **$r$-partite** if for all `e, f ∈ H.edges`
and all `i < j` in `Fin r`, the `i`-th element of `e` strictly precedes the `j`-th element of
`f`. -/
def IsRPartite {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V) : Prop :=
  ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges) (i j : Fin r), i < j →
    e.orderEmbOfFin (H.card_eq e he) i < f.orderEmbOfFin (H.card_eq f hf) j

/-- Definitional characterization of `IsRPartite`. -/
theorem isRPartite_def {r : ℕ} {V : Type*} [LinearOrder V] (H : OrderedMatching r V) :
    IsRPartite H ↔
      ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges) (i j : Fin r), i < j →
        e.orderEmbOfFin (H.card_eq e he) i < f.orderEmbOfFin (H.card_eq f hf) j := Iff.rfl

@[simp, grind =] lemma isRPartite_iff {r : ℕ} {V : Type*} [LinearOrder V]
    (H : OrderedMatching r V) :
    IsRPartite H ↔
      ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges) (i j : Fin r), i < j →
        e.orderEmbOfFin (H.card_eq e he) i < f.orderEmbOfFin (H.card_eq f hf) j := Iff.rfl

/-- Passing to a submatching preserves `IsRPartite`. -/
theorem IsRPartite.submatching {r : ℕ} {V : Type*} [LinearOrder V] {H : OrderedMatching r V}
    (hH : IsRPartite H) {S : Finset (Finset V)} (hS : S ⊆ H.edges) :
    IsRPartite (H.submatching S hS) := by
  intro e he f hf i j hij
  exact hH e (hS he) f (hS hf) i j hij

/-- Mapping an $r$-partite matching along an order embedding yields an $r$-partite matching. -/
theorem IsRPartite.map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H : OrderedMatching r V} (hH : IsRPartite H) (φ : V ↪o W) :
    IsRPartite (H.map φ) := by
  intro e' he' f' hf' i j hij
  have he_ex : ∃ e ∈ H.edges, e.map φ.toEmbedding = e' := Finset.mem_image.mp he'
  have hf_ex : ∃ f ∈ H.edges, f.map φ.toEmbedding = f' := Finset.mem_image.mp hf'
  rcases he_ex with ⟨e, he, rfl⟩
  rcases hf_ex with ⟨f, hf, rfl⟩
  rw [orderEmbOfFin_map φ e (H.card_eq e he) _, orderEmbOfFin_map φ f (H.card_eq f hf) _]
  exact φ.strictMono (hH e he f hf i j hij)

/-- Pulling back `IsRPartite` along an order embedding `OrderedMatching.map`. -/
theorem IsRPartite.of_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {H : OrderedMatching r V} {φ : V ↪o W} (hH : IsRPartite (H.map φ)) :
    IsRPartite H := by
  intro e he f hf i j hij
  have he' : e.map φ.toEmbedding ∈ (H.map φ).edges :=
    Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hf' : f.map φ.toEmbedding ∈ (H.map φ).edges :=
    Finset.mem_image.mpr ⟨f, hf, rfl⟩
  have hlt := hH _ he' _ hf' i j hij
  rw [orderEmbOfFin_map φ e (H.card_eq e he) _,
    orderEmbOfFin_map φ f (H.card_eq f hf) _] at hlt
  exact φ.lt_iff_lt.mp hlt

/-- Mapping along an order embedding `φ : V ↪o W` preserves `maxCliqueSize`. -/
theorem maxCliqueSize_map {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (φ : V ↪o W) (P : Pattern r) :
    maxCliqueSize (H.map φ) P = maxCliqueSize H P := by
  apply le_antisymm
  · rw [maxCliqueSize_le_iff, forall_clique_card_le_map_iff H φ P]
    intro S hS; exact card_le_maxCliqueSize hS
  · rw [maxCliqueSize_le_iff, ← forall_clique_card_le_map_iff H φ P]
    intro S' hS'; exact card_le_maxCliqueSize hS'

/-- On `ℤ`, being $r$-partite is equivalent to `IsCompPartite H (Composition.ones r)`. -/
theorem isRPartite_iff_isCompPartite_ones {r : ℕ} (H : OrderedMatching r ℤ) :
    IsRPartite H ↔ IsCompPartite H (Composition.ones r) := by
  classical
  constructor
  · intro hH
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨fun _ ↦ (1 : ℝ) / 2, fun a b hab ↦ ?_, fun _ z heq ↦ ?_, fun e he i ↦ ?_⟩
      · have hlen0 : (Composition.ones 0).length = 0 := Composition.ones_length 0
        have ha : a.1 = 0 := by have := a.isLt; omega
        have hb : b.1 = 0 := by have := b.isLt; omega
        exact absurd (Fin.ext (ha.trans hb.symm)) hab.ne
      · have hlo : ((0 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; norm_num
        have hhi : (z : ℝ) < ((1 : ℤ) : ℝ) := by rw [← heq]; norm_num
        have h1 := Int.cast_lt.mp hlo
        have h2 := Int.cast_lt.mp hhi
        omega
      · exact Fin.elim0 (Fin.cast (Composition.ones_length 0) i)
    · by_cases hne : H.edges.Nonempty
      · let S (i : Fin r) : Finset ℤ :=
          H.edges.attach.image fun e ↦ e.1.orderEmbOfFin (H.card_eq e.1 e.2) i
        have hSne : ∀ i : Fin r, (S i).Nonempty := fun i ↦ by
          obtain ⟨e, he⟩ := hne
          exact ⟨_, Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hS_lt : ∀ {i j : Fin r}, i < j →
            (S i).max' (hSne i) < (S j).min' (hSne j) := by
          intro i j hij
          obtain ⟨⟨e, he⟩, _, he_eq⟩ :=
            Finset.mem_image.mp (Finset.max'_mem (S i) (hSne i))
          obtain ⟨⟨f, hf⟩, _, hf_eq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (S j) (hSne j))
          rw [← he_eq, ← hf_eq]
          exact hH e he f hf i j hij
        have hlen : (Composition.ones r).length = r := Composition.ones_length r
        let x : Fin ((Composition.ones r).length + 1) → ℝ := fun k ↦
          if hk : k.1 = 0 then ((S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩) : ℝ) - (1 : ℝ) / 2
          else ((S ⟨k.1 - 1, by have := k.isLt; omega⟩).max'
            (hSne ⟨k.1 - 1, by have := k.isLt; omega⟩) : ℝ) + (1 : ℝ) / 2
        have hx_mono : StrictMono x := by
          refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
          have hk_lt : k.1 < r := by have := k.isLt; omega
          by_cases hk0 : k.1 = 0
          · have h0 : (k.castSucc : ℕ) = 0 := hk0
            have h1 : (k.succ : ℕ) ≠ 0 := by simp
            dsimp only [x]
            rw [dite_eq_left h0, dite_eq_right h1]
            have hidx : (⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩ : Fin r) =
                ⟨0, hr⟩ := Fin.ext (by simp [hk0])
            rw [hidx]
            have hle : (S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩) ≤ (S ⟨0, hr⟩).max' (hSne ⟨0, hr⟩) :=
              Finset.min'_le _ _ (Finset.max'_mem _ _)
            have hleR : ((S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩) : ℝ) ≤
                ((S ⟨0, hr⟩).max' (hSne ⟨0, hr⟩) : ℝ) := Int.cast_le.mpr hle
            linarith
          · have h0 : (k.castSucc : ℕ) ≠ 0 := hk0
            have h1 : (k.succ : ℕ) ≠ 0 := by simp
            dsimp only [x]
            rw [dite_eq_right h0, dite_eq_right h1]
            have hlt_fin : (⟨k.1 - 1, by omega⟩ : Fin r) <
                ⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩ := by
              change k.1 - 1 < (k.1 + 1) - 1; omega
            have hltZ : (S ⟨k.1 - 1, by omega⟩).max' (hSne _) <
                (S ⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩).min' (hSne _) :=
              hS_lt hlt_fin
            have hle_mm : (S ⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩).min' (hSne _) ≤
                (S ⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩).max' (hSne _) :=
              Finset.min'_le _ _ (Finset.max'_mem _ _)
            have hlt_int : (S ⟨k.1 - 1, by omega⟩).max' (hSne _) + 1 ≤
                (S ⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩).max' (hSne _) := by
              omega
            have hleR : ((S ⟨k.1 - 1, by omega⟩).max' (hSne _) : ℝ) + 1 ≤
                ((S ⟨(k.succ : ℕ) - 1, by have := k.succ.isLt; omega⟩).max' (hSne _) : ℝ) := by
              exact_mod_cast hlt_int
            have hidx_cast :
                (⟨(k.castSucc : ℕ) - 1, by have := k.castSucc.isLt; omega⟩ : Fin r) =
                  ⟨k.1 - 1, by omega⟩ := Fin.ext rfl
            rw [hidx_cast]
            linarith
        have hx_not : ∀ z : ℤ, ∀ (k : Fin ((Composition.ones r).length + 1)),
            x k ≠ (z : ℝ) := by
          intro z k heq
          dsimp only [x] at heq
          split_ifs at heq with hk
          · set m := (S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩)
            have hlo : ((m - 1 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; push_cast; linarith
            have hhi : (z : ℝ) < (m : ℝ) := by rw [← heq]; linarith
            have h1 := Int.cast_lt.mp hlo
            have h2 := Int.cast_lt.mp hhi
            omega
          · set m := (S ⟨k.1 - 1, by have := k.isLt; omega⟩).max' (hSne _)
            have hlo : (m : ℝ) < (z : ℝ) := by rw [← heq]; linarith
            have hhi : (z : ℝ) < ((m + 1 : ℤ) : ℝ) := by rw [← heq]; push_cast; linarith
            have h1 := Int.cast_lt.mp hlo
            have h2 := Int.cast_lt.mp hhi
            omega
        refine ⟨x, hx_mono, fun k z ↦ hx_not z k, fun e he i ↦ ?_⟩
        let iR : Fin r := ⟨i.1, lt_of_lt_of_eq i.isLt hlen⟩
        let u : ℤ := e.orderEmbOfFin (H.card_eq e he) iR
        have hu_mem_S : u ∈ S iR :=
          Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
        have hslice_eq : edgeSlice e (x i.castSucc) (x i.succ) = {u} := by
          ext z
          rw [mem_edgeSlice, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hz1, hz2⟩
            have hmem_emb : z ∈ Set.range (e.orderEmbOfFin (H.card_eq e he)) := by
              rw [Finset.range_orderEmbOfFin]
              exact Finset.mem_coe.mpr hz
            rcases hmem_emb with ⟨j, rfl⟩
            rcases lt_trichotomy j iR with hlt | rfl | hgt
            · have hj_mem : e.orderEmbOfFin (H.card_eq e he) j ∈ S j :=
                Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
              have hj_le : e.orderEmbOfFin (H.card_eq e he) j ≤ (S j).max' (hSne j) :=
                Finset.le_max' _ _ hj_mem
              have hj_leR : (e.orderEmbOfFin (H.card_eq e he) j : ℝ) ≤
                  ((S j).max' (hSne j) : ℝ) := Int.cast_le.mpr hj_le
              have hx_j : ((S j).max' (hSne j) : ℝ) <
                  x ⟨j.1 + 1, by omega⟩ := by
                dsimp only [x]
                rw [dite_eq_right (Nat.succ_ne_zero j.1)]
                have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin r) = j := Fin.ext (by simp)
                rw [hidx]; linarith
              have hx_mono_le : x ⟨j.1 + 1, by omega⟩ ≤ x i.castSucc :=
                hx_mono.monotone
                  (show (⟨j.1 + 1, by omega⟩ : Fin ((Composition.ones r).length + 1)) ≤
                    i.castSucc from Fin.le_def.mpr hlt)
              linarith
            · rfl
            · have hj_mem : e.orderEmbOfFin (H.card_eq e he) j ∈ S j :=
                Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
              have hj_ge : (S j).min' (hSne j) ≤ e.orderEmbOfFin (H.card_eq e he) j :=
                Finset.min'_le _ _ hj_mem
              have hS_ji : (S iR).max' (hSne iR) < (S j).min' (hSne j) := hS_lt hgt
              have hlt_int : (S iR).max' (hSne iR) + 1 ≤
                  e.orderEmbOfFin (H.card_eq e he) j := by omega
              have hlt_R : ((S iR).max' (hSne iR) : ℝ) + 1 ≤
                  (e.orderEmbOfFin (H.card_eq e he) j : ℝ) := by exact_mod_cast hlt_int
              have hx_succ : x i.succ = ((S iR).max' (hSne iR) : ℝ) + (1 : ℝ) / 2 := by
                dsimp only [x]
                rw [dite_eq_right (by simp)]
                have hidx : (⟨(i.succ : ℕ) - 1, by have := i.succ.isLt; omega⟩ : Fin r) = iR :=
                  Fin.ext (by simp [iR])
                rw [hidx]
              linarith
          · rintro rfl
            refine ⟨Finset.orderEmbOfFin_mem e (H.card_eq e he) iR, ?_, ?_⟩
            · by_cases hi0 : i.1 = 0
              · have h0 : (i.castSucc : ℕ) = 0 := hi0
                have hx0 : x i.castSucc = ((S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩) : ℝ) - (1 : ℝ) / 2 := by
                  dsimp only [x]; rw [dite_eq_left h0]
                have hiR0 : iR = ⟨0, hr⟩ := Fin.ext hi0
                have hmin_le : (S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩) ≤ u :=
                  Finset.min'_le _ _ (hiR0 ▸ hu_mem_S)
                have hmin_R : ((S ⟨0, hr⟩).min' (hSne ⟨0, hr⟩) : ℝ) ≤ (u : ℝ) :=
                  Int.cast_le.mpr hmin_le
                linarith
              · let im : Fin r := ⟨i.1 - 1, by omega⟩
                have h0 : (i.castSucc : ℕ) ≠ 0 := hi0
                have hx_lo : x i.castSucc = ((S im).max' (hSne im) : ℝ) + (1 : ℝ) / 2 := by
                  dsimp only [x]; rw [dite_eq_right h0]
                  have hidx : (⟨(i.castSucc : ℕ) - 1, by have := i.castSucc.isLt; omega⟩ :
                      Fin r) = im := Fin.ext rfl
                  rw [hidx]
                have him_lt : im < iR := by change i.1 - 1 < i.1; omega
                have hlt_S : (S im).max' (hSne im) < (S iR).min' (hSne iR) := hS_lt him_lt
                have hmin_le : (S iR).min' (hSne iR) ≤ u := Finset.min'_le _ _ hu_mem_S
                have hlt_int : (S im).max' (hSne im) + 1 ≤ u := by omega
                have hlt_R : ((S im).max' (hSne im) : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hlt_int
                linarith
            · have hx_hi : x i.succ = ((S iR).max' (hSne iR) : ℝ) + (1 : ℝ) / 2 := by
                dsimp only [x]; rw [dite_eq_right (by simp)]
                have hidx : (⟨(i.succ : ℕ) - 1, by have := i.succ.isLt; omega⟩ : Fin r) = iR :=
                  Fin.ext (by simp [iR])
                rw [hidx]
              have hle_R : (u : ℝ) ≤ ((S iR).max' (hSne iR) : ℝ) :=
                Int.cast_le.mpr (Finset.le_max' _ _ hu_mem_S)
              linarith
        rw [hslice_eq, Finset.card_singleton, Composition.ones_blocksFun]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨fun k ↦ (k.1 : ℝ) + (1 : ℝ) / 2, fun a b hab ↦ ?_, fun k z heq ↦ ?_,
          fun e he ↦ by rw [hne] at he; exact (Finset.notMem_empty _ he).elim⟩
        · change a.1 < b.1 at hab
          have : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
          linarith
        · have hlo : ((k.1 : ℤ) : ℝ) < (z : ℝ) := by rw [← heq]; push_cast; linarith
          have hhi : (z : ℝ) < (((k.1 + 1 : ℕ) : ℤ) : ℝ) := by rw [← heq]; push_cast; linarith
          have h1 := Int.cast_lt.mp hlo
          have h2 := Int.cast_lt.mp hhi
          omega
  · rintro ⟨x, hx⟩
    intro e he f hf i j hij
    have hlen : (Composition.ones r).length = r := Composition.ones_length r
    let castR : Fin r → Fin (Composition.ones r).length := fun t ↦
      ⟨t.1, hlen.symm ▸ t.isLt⟩
    have he_emb : ∀ (g : Finset ℤ) (hg : g ∈ H.edges) (k : Fin r),
        g.orderEmbOfFin (H.card_eq g hg) k ∈
          edgeSlice g (x (castR k).castSucc) (x (castR k).succ) := by
      intro g hg k
      have hcard1 : ∀ t : Fin r,
          (edgeSlice g (x (castR t).castSucc) (x (castR t).succ)).card = 1 := fun t ↦ by
        rw [hx.2.2 g hg (castR t), Composition.ones_blocksFun]
      let ex (t : Fin r) :
          ∃ z : ℤ, edgeSlice g (x (castR t).castSucc) (x (castR t).succ) = {z} :=
        Finset.card_eq_one.mp (hcard1 t)
      let pick (t : Fin r) : ℤ := (ex t).choose
      have hpick_mem : ∀ t : Fin r,
          pick t ∈ edgeSlice g (x (castR t).castSucc) (x (castR t).succ) := fun t ↦ by
        have hspec : edgeSlice g (x (castR t).castSucc) (x (castR t).succ) = {pick t} :=
          (ex t).choose_spec
        have hmem : pick t ∈ ({pick t} : Finset ℤ) := Finset.mem_singleton_self _
        rwa [← hspec] at hmem
      have hpick_eq : pick = g.orderEmbOfFin (H.card_eq g hg) := by
        refine Finset.orderEmbOfFin_unique (H.card_eq g hg) ?_ ?_
        · intro t; exact (mem_edgeSlice.mp (hpick_mem t)).1
        · intro a b hab
          have ha := (mem_edgeSlice.mp (hpick_mem a)).2
          have hb := (mem_edgeSlice.mp (hpick_mem b)).2
          have hle : (castR a).succ ≤ (castR b).castSucc := Fin.le_def.mpr hab
          have hleR := hx.1.monotone hle
          have hltR : (pick a : ℝ) < (pick b : ℝ) := by linarith
          exact Int.cast_lt.mp hltR
      rw [← hpick_eq]; exact hpick_mem k
    have hi_mem := (mem_edgeSlice.mp (he_emb e he i)).2
    have hj_mem := (mem_edgeSlice.mp (he_emb f hf j)).2
    have hle : (castR i).succ ≤ (castR j).castSucc := Fin.le_def.mpr hij
    have hleR := hx.1.monotone hle
    have hltR : (e.orderEmbOfFin (H.card_eq e he) i : ℝ) <
        (f.orderEmbOfFin (H.card_eq f hf) j : ℝ) := by linarith
    exact Int.cast_lt.mp hltR

/-- Every $r$-partite ordered matching on an arbitrary linear order `V` admits an $r$-partite
integer realization `H' : OrderedMatching r ℤ` with identical size and identical `maxCliqueSize`
for every pattern. -/
theorem IsRPartite.exists_int_realization {r : ℕ} {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hH : IsRPartite H) :
    ∃ H' : OrderedMatching r ℤ,
      H'.size = H.size ∧ IsRPartite H' ∧
        ∀ P : Pattern r, maxCliqueSize H' P = maxCliqueSize H P := by
  classical
  let embV : Fin H.vertexSet.card ↪o V := H.vertexSet.orderEmbOfFin rfl
  let embZ : Fin H.vertexSet.card ↪o ℤ :=
    OrderEmbedding.ofStrictMono (fun k : Fin H.vertexSet.card ↦ ((k : ℕ) : ℤ))
      (fun a b hab ↦ Int.ofNat_lt.mpr hab)
  let pullEdge (e : Finset V) : Finset (Fin H.vertexSet.card) :=
    Finset.univ.filter (fun k ↦ embV k ∈ e)
  have hmap_pull : ∀ e ∈ H.edges, (pullEdge e).map embV.toEmbedding = e := by
    intro e he
    ext v
    simp only [Finset.mem_map, pullEdge, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hv
      have hmem : v ∈ Set.range embV := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (H.mem_vertexSet.mpr ⟨e, he, hv⟩)
      rcases hmem with ⟨k, rfl⟩; exact ⟨k, hv, rfl⟩
  let Hfin : OrderedMatching r (Fin H.vertexSet.card) :=
    { edges := H.edges.image pullEdge
      edge_card := fun e' he' ↦ by
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        have hc := hmap_pull e he
        have : ((pullEdge e).map embV.toEmbedding).card = (pullEdge e).card := Finset.card_map _
        rw [← this, hc, H.card_eq e he]
      pairwise_disjoint := fun e₁' he₁' e₂' he₂' hne ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁') with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂') with ⟨e₂, he₂, rfl⟩
        have h12 : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
        refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ Finset.disjoint_left.mp
          (H.disjoint_of_ne he₁ he₂ h12) (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 }
  have hHfin_map : Hfin.map embV = H := by
    refine OrderedMatching.ext (Finset.ext fun e ↦ ?_)
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨_, hmem, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨e₀, he₀, rfl⟩
      rwa [hmap_pull e₀ he₀]
    · intro he
      exact Finset.mem_image.mpr
        ⟨pullEdge e, Finset.mem_image.mpr ⟨e, he, rfl⟩, hmap_pull e he⟩
  have hHfin_part : IsRPartite Hfin := IsRPartite.of_map (hHfin_map.symm ▸ hH)
  refine ⟨Hfin.map embZ, ?_, hHfin_part.map embZ, fun P ↦ ?_⟩
  · rw [OrderedMatching.size_map, ← OrderedMatching.size_map Hfin embV, hHfin_map]
  · rw [maxCliqueSize_map, ← maxCliqueSize_map Hfin embV P, hHfin_map]

/-- If `H` is $r$-partite (`0 < r`) and `P ∉ patternClass hr (Composition.ones r)`, then
`maxCliqueSize H P ≤ 1`. -/
theorem maxCliqueSize_le_one_of_isRPartite {r : ℕ} (hr : 0 < r) {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hH : IsRPartite H) {P : Pattern r}
    (hP : P ∉ patternClass hr (Composition.ones r)) :
    maxCliqueSize H P ≤ 1 := by
  obtain ⟨H', _, hH', hcl⟩ := hH.exists_int_realization
  rw [← hcl P, maxCliqueSize_le_one_iff]
  intro e he f hf hne hpat
  have hiw : IsIntervalWiseCompPartite H' (Composition.ones r) :=
    (isIntervalWiseCompPartite_ones_iff H').mpr ((isRPartite_iff_isCompPartite_ones H').mp hH')
  have hmem := edgePairPattern_mem_patternClass_of_isIntervalWiseCompPartite hr hiw he hf hne
  exact hP (hpat ▸ hmem)

/-- If `H` is nonempty and $r$-partite (`0 < r`), then `maxCliqueSize H P = 1` for every
`P ∉ patternClass hr (Composition.ones r)`. -/
theorem maxCliqueSize_eq_one_of_isRPartite {r : ℕ} (hr : 0 < r) {V : Type*} [LinearOrder V]
    {H : OrderedMatching r V} (hne : H.edges.Nonempty) (hH : IsRPartite H) {P : Pattern r}
    (hP : P ∉ patternClass hr (Composition.ones r)) :
    maxCliqueSize H P = 1 :=
  le_antisymm (maxCliqueSize_le_one_of_isRPartite hr hH hP) (one_le_maxCliqueSize hne P)

end RPartite

/-! ### Canonical lexicographic blow-up $\mathcal{H}[\mathcal{H}_r]$ and $\eqref{Lp}$ -/

section BlowUp

/-- Edge of the lexicographic blow-up on `V ×ₗ W`: pairs the `i`-th vertex of `e` with the
`i`-th vertex of `f` for each `i : Fin r`. -/
def blowUpEdge {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (e : Finset V) (he : e.card = r) (f : Finset W) (hf : f.card = r) : Finset (V ×ₗ W) :=
  (Finset.univ : Finset (Fin r)).image fun i ↦
    toLex (e.orderEmbOfFin he i, f.orderEmbOfFin hf i)

@[simp, grind =] lemma mem_blowUpEdge {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (e : Finset V) (he : e.card = r) (f : Finset W) (hf : f.card = r) {p : V ×ₗ W} :
    p ∈ blowUpEdge e he f hf ↔
      ∃ i : Fin r, toLex (e.orderEmbOfFin he i, f.orderEmbOfFin hf i) = p := by
  simp [blowUpEdge]

/-- `blowUpEdge e he f hf` has cardinality `r`. -/
theorem blowUpEdge_card {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (e : Finset V) (he : e.card = r) (f : Finset W) (hf : f.card = r) :
    (blowUpEdge e he f hf).card = r := by
  have hinj : Function.Injective (fun i : Fin r ↦
      toLex (e.orderEmbOfFin he i, f.orderEmbOfFin hf i)) := by
    intro a b hab
    have hfst : e.orderEmbOfFin he a = e.orderEmbOfFin he b :=
      congrArg (fun p : V ×ₗ W ↦ (ofLex p).1) hab
    exact (e.orderEmbOfFin he).injective hfst
  rw [blowUpEdge, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The `i`-th vertex of `blowUpEdge e he f hf` in `V ×ₗ W`. -/
theorem orderEmbOfFin_blowUpEdge {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (e : Finset V) (he : e.card = r) (f : Finset W) (hf : f.card = r) (i : Fin r) :
    (blowUpEdge e he f hf).orderEmbOfFin (blowUpEdge_card e he f hf) i =
      toLex (e.orderEmbOfFin he i, f.orderEmbOfFin hf i) := by
  have hfun : (fun k : Fin r ↦ toLex (e.orderEmbOfFin he k, f.orderEmbOfFin hf k)) =
      ((blowUpEdge e he f hf).orderEmbOfFin (blowUpEdge_card e he f hf) : Fin r → V ×ₗ W) := by
    refine Finset.orderEmbOfFin_unique (blowUpEdge_card e he f hf) ?_ ?_
    · intro k; exact (mem_blowUpEdge e he f hf).mpr ⟨k, rfl⟩
    · intro a b hab
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl ((e.orderEmbOfFin he).strictMono hab)
  exact (congr_fun hfun i).symm

/-- Distinct edge pairs `(e₁, f₁) ≠ (e₂, f₂)` from two matchings yield disjoint blow-up edges. -/
theorem disjoint_blowUpEdge {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {e₁ e₂ : Finset V} (he₁ : e₁.card = r) (he₂ : e₂.card = r)
    {f₁ f₂ : Finset W} (hf₁ : f₁.card = r) (hf₂ : f₂.card = r)
    (hdisj_e : e₁ ≠ e₂ → Disjoint e₁ e₂) (hdisj_f : f₁ ≠ f₂ → Disjoint f₁ f₂)
    (hne : e₁ ≠ e₂ ∨ f₁ ≠ f₂) :
    Disjoint (blowUpEdge e₁ he₁ f₁ hf₁) (blowUpEdge e₂ he₂ f₂ hf₂) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rcases (mem_blowUpEdge e₁ he₁ f₁ hf₁).mp hp₁ with ⟨i, hi⟩
  rcases (mem_blowUpEdge e₂ he₂ f₂ hf₂).mp hp₂ with ⟨j, hj⟩
  have hpe : e₁.orderEmbOfFin he₁ i = e₂.orderEmbOfFin he₂ j :=
    congrArg (fun q : V ×ₗ W ↦ (ofLex q).1) (hi.trans hj.symm)
  have hpf : f₁.orderEmbOfFin hf₁ i = f₂.orderEmbOfFin hf₂ j :=
    congrArg (fun q : V ×ₗ W ↦ (ofLex q).2) (hi.trans hj.symm)
  have he_eq : e₁ = e₂ := by
    by_contra hne_e
    exact Finset.disjoint_left.mp (hdisj_e hne_e)
      (Finset.orderEmbOfFin_mem e₁ he₁ i) (hpe ▸ Finset.orderEmbOfFin_mem e₂ he₂ j)
  subst he_eq
  have hij : i = j := (e₁.orderEmbOfFin he₁).injective hpe
  subst hij
  have hf_eq : f₁ = f₂ := by
    by_contra hne_f
    exact Finset.disjoint_left.mp (hdisj_f hne_f)
      (Finset.orderEmbOfFin_mem f₁ hf₁ i) (hpf ▸ Finset.orderEmbOfFin_mem f₂ hf₂ i)
  rcases hne with h | h
  · exact h rfl
  · exact h hf_eq

/-- The canonical **blow-up** `blowUp H Hr : OrderedMatching r (V ×ₗ W)` of `H` by `Hr`,
replacing each vertex of `H` with a contiguous block of `Hr.size` copies ordered
lexicographically on `V ×ₗ W`. -/
def blowUp {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (Hr : OrderedMatching r W) : OrderedMatching r (V ×ₗ W) where
  edges := (H.edges.attach ×ˢ Hr.edges.attach).image fun p ↦
    blowUpEdge p.1.1 (H.card_eq p.1.1 p.1.2) p.2.1 (Hr.card_eq p.2.1 p.2.2)
  edge_card g hg := by
    rcases Finset.mem_image.mp hg with ⟨⟨⟨e, he⟩, ⟨f, hf⟩⟩, _, rfl⟩
    exact blowUpEdge_card e (H.card_eq e he) f (Hr.card_eq f hf)
  pairwise_disjoint g₁ hg₁ g₂ hg₂ hne := by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg₁) with ⟨⟨⟨e₁, he₁⟩, ⟨f₁, hf₁⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg₂) with ⟨⟨⟨e₂, he₂⟩, ⟨f₂, hf₂⟩⟩, _, rfl⟩
    have hpair : e₁ ≠ e₂ ∨ f₁ ≠ f₂ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨rfl, rfl⟩
      exact hne rfl
    exact disjoint_blowUpEdge (H.card_eq e₁ he₁) (H.card_eq e₂ he₂)
      (Hr.card_eq f₁ hf₁) (Hr.card_eq f₂ hf₂)
      (fun h ↦ H.disjoint_of_ne he₁ he₂ h) (fun h ↦ Hr.disjoint_of_ne hf₁ hf₂ h) hpair

/-- Membership characterization for `(blowUp H Hr).edges`. -/
theorem mem_blowUp_edges {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (Hr : OrderedMatching r W) {g : Finset (V ×ₗ W)} :
    g ∈ (blowUp H Hr).edges ↔
      ∃ (e : Finset V) (he : e ∈ H.edges) (f : Finset W) (hf : f ∈ Hr.edges),
        blowUpEdge e (H.card_eq e he) f (Hr.card_eq f hf) = g := by
  simp [blowUp]

/-- The blow-up `blowUp H Hr` has size `H.size * Hr.size`. -/
theorem blowUp_size {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) (Hr : OrderedMatching r W) :
    (blowUp H Hr).size = H.size * Hr.size := by
  rw [OrderedMatching.size_eq_card, blowUp, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_attach, Finset.card_attach,
      OrderedMatching.size_eq_card, OrderedMatching.size_eq_card]
  · intro ⟨⟨e₁, he₁⟩, ⟨f₁, hf₁⟩⟩ _ ⟨⟨e₂, he₂⟩, ⟨f₂, hf₂⟩⟩ _ heq
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have he : e₁ = e₂ := by
        rw [Finset.card_eq_zero.mp (H.card_eq e₁ he₁), Finset.card_eq_zero.mp (H.card_eq e₂ he₂)]
      have hf : f₁ = f₂ := by
        rw [Finset.card_eq_zero.mp (Hr.card_eq f₁ hf₁), Finset.card_eq_zero.mp (Hr.card_eq f₂ hf₂)]
      subst he; subst hf; rfl
    · have h0_mem : toLex (e₁.orderEmbOfFin (H.card_eq e₁ he₁) ⟨0, hr⟩,
          f₁.orderEmbOfFin (Hr.card_eq f₁ hf₁) ⟨0, hr⟩) ∈
          blowUpEdge e₂ (H.card_eq e₂ he₂) f₂ (Hr.card_eq f₂ hf₂) := by
        dsimp only at heq
        rw [← heq]
        exact (mem_blowUpEdge _ _ _ _).mpr ⟨⟨0, hr⟩, rfl⟩
      rcases (mem_blowUpEdge _ _ _ _).mp h0_mem with ⟨j, hj⟩
      have he0 : e₂.orderEmbOfFin (H.card_eq e₂ he₂) j =
          e₁.orderEmbOfFin (H.card_eq e₁ he₁) ⟨0, hr⟩ :=
        congrArg (fun p : V ×ₗ W ↦ (ofLex p).1) hj
      have hf0 : f₂.orderEmbOfFin (Hr.card_eq f₂ hf₂) j =
          f₁.orderEmbOfFin (Hr.card_eq f₁ hf₁) ⟨0, hr⟩ :=
        congrArg (fun p : V ×ₗ W ↦ (ofLex p).2) hj
      have he_eq : e₁ = e₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (H.disjoint_of_ne he₁ he₂ hne)
          (Finset.orderEmbOfFin_mem e₁ (H.card_eq e₁ he₁) ⟨0, hr⟩)
          (he0 ▸ Finset.orderEmbOfFin_mem e₂ (H.card_eq e₂ he₂) j)
      have hf_eq : f₁ = f₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (Hr.disjoint_of_ne hf₁ hf₂ hne)
          (Finset.orderEmbOfFin_mem f₁ (Hr.card_eq f₁ hf₁) ⟨0, hr⟩)
          (hf0 ▸ Finset.orderEmbOfFin_mem f₂ (Hr.card_eq f₂ hf₂) j)
      subst he_eq; subst hf_eq; rfl

/-- Any two blow-up edges lying over distinct edges `e₁ ≠ e₂` of `H` form the same pattern as
`e₁` and `e₂`. -/
theorem edgePairPattern_blowUp_snd {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {e₁ e₂ : Finset V} (he₁ : e₁.card = r) (he₂ : e₂.card = r) (hdisj_e : Disjoint e₁ e₂)
    {f₁ f₂ : Finset W} (hf₁ : f₁.card = r) (hf₂ : f₂.card = r)
    (hdisj_b : Disjoint (blowUpEdge e₁ he₁ f₁ hf₁) (blowUpEdge e₂ he₂ f₂ hf₂)) :
    edgePairPattern (blowUpEdge e₁ he₁ f₁ hf₁) (blowUpEdge e₂ he₂ f₂ hf₂)
      (blowUpEdge_card e₁ he₁ f₁ hf₁) (blowUpEdge_card e₂ he₂ f₂ hf₂) hdisj_b =
      edgePairPattern e₁ e₂ he₁ he₂ hdisj_e := by
  let ψ : V ×ₗ W → V := fun p ↦ (ofLex p).1
  have himg1 : (blowUpEdge e₁ he₁ f₁ hf₁).image ψ = e₁ := by
    ext v
    simp only [Finset.mem_image, mem_blowUpEdge, ψ]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem e₁ he₁ i
    · intro hv
      have hmem : v ∈ Set.range (e₁.orderEmbOfFin he₁) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hv
      rcases hmem with ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have himg2 : (blowUpEdge e₂ he₂ f₂ hf₂).image ψ = e₂ := by
    ext v
    simp only [Finset.mem_image, mem_blowUpEdge, ψ]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem e₂ he₂ i
    · intro hv
      have hmem : v ∈ Set.range (e₂.orderEmbOfFin he₂) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hv
      rcases hmem with ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hmono : ∀ p ∈ blowUpEdge e₁ he₁ f₁ hf₁ ∪ blowUpEdge e₂ he₂ f₂ hf₂,
      ∀ q ∈ blowUpEdge e₁ he₁ f₁ hf₁ ∪ blowUpEdge e₂ he₂ f₂ hf₂, p < q → ψ p < ψ q := by
    intro p hp q hq hpq
    rw [Prod.Lex.lt_iff] at hpq
    rcases hpq with hlt | ⟨heq, hlt_w⟩
    · exact hlt
    · exfalso
      simp only [Finset.mem_union, mem_blowUpEdge] at hp hq
      rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hq with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp only [ofLex_toLex] at heq hlt_w
        have hij := (e₁.orderEmbOfFin he₁).injective heq
        subst hij
        exact lt_irrefl _ hlt_w
      · simp only [ofLex_toLex] at heq
        exact Finset.disjoint_left.mp hdisj_e
          (Finset.orderEmbOfFin_mem e₁ he₁ i) (heq ▸ Finset.orderEmbOfFin_mem e₂ he₂ j)
      · simp only [ofLex_toLex] at heq
        exact Finset.disjoint_left.mp hdisj_e
          (heq.symm ▸ Finset.orderEmbOfFin_mem e₁ he₁ j) (Finset.orderEmbOfFin_mem e₂ he₂ i)
      · simp only [ofLex_toLex] at heq hlt_w
        have hij := (e₂.orderEmbOfFin he₂).injective heq
        subst hij
        exact lt_irrefl _ hlt_w
  have hres := edgePairPattern_image (blowUpEdge_card e₁ he₁ f₁ hf₁)
    (blowUpEdge_card e₂ he₂ f₂ hf₂) hdisj_b ψ hmono (by rw [himg1, he₁]) (by rw [himg2, he₂])
    (by rw [himg1, himg2]; exact hdisj_e)
  have hcongr : ∀ {A B : Finset V} (hA : A = e₁) (hB : B = e₂) hA' hB' hD',
      edgePairPattern A B hA' hB' hD' = edgePairPattern e₁ e₂ he₁ he₂ hdisj_e := by
    rintro A B rfl rfl _ _ _; rfl
  exact hres.symm.trans (hcongr himg1 himg2 _ _ _)

/-- Any two blow-up edges lying over the same edge `e` of `H` and distinct edges `f₁ ≠ f₂` of an
$r$-partite matching `Hr` form the exact same pattern as `f₁` and `f₂`. -/
theorem edgePairPattern_blowUp_fst {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    {Hr : OrderedMatching r W} (hHr : IsRPartite Hr)
    {e : Finset V} (he : e.card = r)
    {f₁ f₂ : Finset W} (hf₁ : f₁ ∈ Hr.edges) (hf₂ : f₂ ∈ Hr.edges) (hne_f : f₁ ≠ f₂)
    (hdisj_b : Disjoint (blowUpEdge e he f₁ (Hr.card_eq f₁ hf₁))
      (blowUpEdge e he f₂ (Hr.card_eq f₂ hf₂))) :
    edgePairPattern (blowUpEdge e he f₁ (Hr.card_eq f₁ hf₁))
      (blowUpEdge e he f₂ (Hr.card_eq f₂ hf₂))
      (blowUpEdge_card e he f₁ (Hr.card_eq f₁ hf₁))
      (blowUpEdge_card e he f₂ (Hr.card_eq f₂ hf₂)) hdisj_b =
      edgePairPattern f₁ f₂ (Hr.card_eq f₁ hf₁) (Hr.card_eq f₂ hf₂)
        (Hr.disjoint_of_ne hf₁ hf₂ hne_f) := by
  let ψ : V ×ₗ W → W := fun p ↦ (ofLex p).2
  have himg1 : (blowUpEdge e he f₁ (Hr.card_eq f₁ hf₁)).image ψ = f₁ := by
    ext w
    simp only [Finset.mem_image, mem_blowUpEdge, ψ]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem f₁ (Hr.card_eq f₁ hf₁) i
    · intro hw
      have hmem : w ∈ Set.range (f₁.orderEmbOfFin (Hr.card_eq f₁ hf₁)) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hw
      rcases hmem with ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have himg2 : (blowUpEdge e he f₂ (Hr.card_eq f₂ hf₂)).image ψ = f₂ := by
    ext w
    simp only [Finset.mem_image, mem_blowUpEdge, ψ]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact Finset.orderEmbOfFin_mem f₂ (Hr.card_eq f₂ hf₂) i
    · intro hw
      have hmem : w ∈ Set.range (f₂.orderEmbOfFin (Hr.card_eq f₂ hf₂)) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hw
      rcases hmem with ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hmono : ∀ p ∈ blowUpEdge e he f₁ (Hr.card_eq f₁ hf₁) ∪
      blowUpEdge e he f₂ (Hr.card_eq f₂ hf₂),
      ∀ q ∈ blowUpEdge e he f₁ (Hr.card_eq f₁ hf₁) ∪
      blowUpEdge e he f₂ (Hr.card_eq f₂ hf₂), p < q → ψ p < ψ q := by
    intro p hp q hq hpq
    simp only [Finset.mem_union, mem_blowUpEdge] at hp hq
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hq with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Prod.Lex.toLex_lt_toLex] at hpq
      rcases hpq with hlt | ⟨_, hlt_w⟩
      · exact hHr f₁ hf₁ f₁ hf₁ i j ((e.orderEmbOfFin he).lt_iff_lt.mp hlt)
      · exact hlt_w
    · rw [Prod.Lex.toLex_lt_toLex] at hpq
      rcases hpq with hlt | ⟨_, hlt_w⟩
      · exact hHr f₁ hf₁ f₂ hf₂ i j ((e.orderEmbOfFin he).lt_iff_lt.mp hlt)
      · exact hlt_w
    · rw [Prod.Lex.toLex_lt_toLex] at hpq
      rcases hpq with hlt | ⟨_, hlt_w⟩
      · exact hHr f₂ hf₂ f₁ hf₁ i j ((e.orderEmbOfFin he).lt_iff_lt.mp hlt)
      · exact hlt_w
    · rw [Prod.Lex.toLex_lt_toLex] at hpq
      rcases hpq with hlt | ⟨_, hlt_w⟩
      · exact hHr f₂ hf₂ f₂ hf₂ i j ((e.orderEmbOfFin he).lt_iff_lt.mp hlt)
      · exact hlt_w
  have hres := edgePairPattern_image (blowUpEdge_card e he f₁ (Hr.card_eq f₁ hf₁))
    (blowUpEdge_card e he f₂ (Hr.card_eq f₂ hf₂)) hdisj_b ψ hmono
    (by rw [himg1, Hr.card_eq f₁ hf₁]) (by rw [himg2, Hr.card_eq f₂ hf₂])
    (by rw [himg1, himg2]; exact Hr.disjoint_of_ne hf₁ hf₂ hne_f)
  have hcongr : ∀ {A B : Finset W} (hA : A = f₁) (hB : B = f₂) hA' hB' hD',
      edgePairPattern A B hA' hB' hD' = edgePairPattern f₁ f₂ (Hr.card_eq f₁ hf₁)
        (Hr.card_eq f₂ hf₂) (Hr.disjoint_of_ne hf₁ hf₂ hne_f) := by
    rintro A B rfl rfl _ _ _; rfl
  exact hres.symm.trans (hcongr himg1 himg2 _ _ _)

/-- Submultiplicativity of maximum $P$-clique sizes under blow-up: for any
`H : OrderedMatching r V`, any $r$-partite matching `Hr : OrderedMatching r W`, and any
$r$-pattern `P`, `maxCliqueSize (blowUp H Hr) P ≤ maxCliqueSize H P * maxCliqueSize Hr P`. -/
theorem maxCliqueSize_blowUp_le {r : ℕ} {V W : Type*} [LinearOrder V] [LinearOrder W]
    (H : OrderedMatching r V) {Hr : OrderedMatching r W} (hHr : IsRPartite Hr) (P : Pattern r) :
    maxCliqueSize (blowUp H Hr) P ≤ maxCliqueSize H P * maxCliqueSize Hr P := by
  classical
  rw [maxCliqueSize_le_iff]
  intro S hS
  let SH : Finset (Finset V) :=
    H.edges.filter fun e ↦ ∃ he : e ∈ H.edges, ∃ f : Finset W, ∃ hf : f ∈ Hr.edges,
      blowUpEdge e (H.card_eq e he) f (Hr.card_eq f hf) ∈ S
  let Se (e : Finset V) (he : e ∈ H.edges) : Finset (Finset W) :=
    Hr.edges.filter fun f ↦ ∃ hf : f ∈ Hr.edges,
      blowUpEdge e (H.card_eq e he) f (Hr.card_eq f hf) ∈ S
  have hSH_sub : SH ⊆ H.edges := Finset.filter_subset _ _
  have hSH_cl : IsPatternClique H P SH := by
    refine isPatternClique_of_forall hSH_sub fun e₁ he₁ e₂ he₂ hne ↦ ?_
    obtain ⟨he₁', f₁, hf₁, hg₁⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨he₂', f₂, hf₂, hg₂⟩ := (Finset.mem_filter.mp he₂).2
    have hdisj_b := disjoint_blowUpEdge (H.card_eq e₁ he₁') (H.card_eq e₂ he₂')
      (Hr.card_eq f₁ hf₁) (Hr.card_eq f₂ hf₂)
      (fun h ↦ H.disjoint_of_ne he₁' he₂' h) (fun h ↦ Hr.disjoint_of_ne hf₁ hf₂ h) (Or.inl hne)
    have hne_g : blowUpEdge e₁ (H.card_eq e₁ he₁') f₁ (Hr.card_eq f₁ hf₁) ≠
        blowUpEdge e₂ (H.card_eq e₂ he₂') f₂ (Hr.card_eq f₂ hf₂) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exfalso
        have h1 : e₁ = ∅ := Finset.card_eq_zero.mp (H.card_eq e₁ he₁')
        have h2 : e₂ = ∅ := Finset.card_eq_zero.mp (H.card_eq e₂ he₂')
        exact hne (h1.trans h2.symm)
      · intro heq
        rw [heq, Finset.disjoint_self_iff_empty] at hdisj_b
        have hc := blowUpEdge_card e₂ (H.card_eq e₂ he₂') f₂ (Hr.card_eq f₂ hf₂)
        rw [hdisj_b, Finset.card_empty] at hc
        omega
    have hpat := hS.pattern_eq hg₁ hg₂ hne_g
    rw [edgePairPattern_blowUp_snd (H.card_eq e₁ he₁') (H.card_eq e₂ he₂')
      (H.disjoint_of_ne he₁' he₂' hne) (Hr.card_eq f₁ hf₁) (Hr.card_eq f₂ hf₂) _] at hpat
    exact hpat
  have hSH_card : SH.card ≤ maxCliqueSize H P := card_le_maxCliqueSize hSH_cl
  have hSe_card : ∀ (e : Finset V) (he : e ∈ H.edges), (Se e he).card ≤ maxCliqueSize Hr P := by
    intro e he
    refine card_le_maxCliqueSize (isPatternClique_of_forall (Finset.filter_subset _ _) ?_)
    intro f₁ hf₁S f₂ hf₂S hne_f
    obtain ⟨hf₁', hg₁⟩ := (Finset.mem_filter.mp hf₁S).2
    obtain ⟨hf₂', hg₂⟩ := (Finset.mem_filter.mp hf₂S).2
    have hdisj_b := disjoint_blowUpEdge (H.card_eq e he) (H.card_eq e he)
      (Hr.card_eq f₁ hf₁') (Hr.card_eq f₂ hf₂')
      (fun h ↦ (h rfl).elim) (fun h ↦ Hr.disjoint_of_ne hf₁' hf₂' h) (Or.inr hne_f)
    have hne_g : blowUpEdge e (H.card_eq e he) f₁ (Hr.card_eq f₁ hf₁') ≠
        blowUpEdge e (H.card_eq e he) f₂ (Hr.card_eq f₂ hf₂') := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exfalso
        have h1 : f₁ = ∅ := Finset.card_eq_zero.mp (Hr.card_eq f₁ hf₁')
        have h2 : f₂ = ∅ := Finset.card_eq_zero.mp (Hr.card_eq f₂ hf₂')
        exact hne_f (h1.trans h2.symm)
      · intro heq
        rw [heq, Finset.disjoint_self_iff_empty] at hdisj_b
        have hc := blowUpEdge_card e (H.card_eq e he) f₂ (Hr.card_eq f₂ hf₂')
        rw [hdisj_b, Finset.card_empty] at hc
        omega
    have hpat := hS.pattern_eq hg₁ hg₂ hne_g
    rw [edgePairPattern_blowUp_fst hHr (H.card_eq e he) hf₁' hf₂' hne_f _] at hpat
    exact hpat
  have hcover : S ⊆ SH.attach.biUnion fun e ↦
      (Se e.1 (hSH_sub e.2)).attach.image fun f ↦
        blowUpEdge e.1 (H.card_eq e.1 (hSH_sub e.2)) f.1
          (Hr.card_eq f.1 ((Finset.mem_filter.mp f.2).1)) := by
    intro g hgS
    rcases (mem_blowUp_edges H Hr).mp (hS.1 hgS) with ⟨e, he, f, hf, rfl⟩
    have heSH : e ∈ SH := Finset.mem_filter.mpr ⟨he, he, f, hf, hgS⟩
    have hfSe : f ∈ Se e (hSH_sub heSH) := Finset.mem_filter.mpr ⟨hf, hf, hgS⟩
    exact Finset.mem_biUnion.mpr ⟨⟨e, heSH⟩, Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨⟨f, hfSe⟩, Finset.mem_attach _ _, rfl⟩⟩
  calc S.card
      ≤ (SH.attach.biUnion fun e ↦
          (Se e.1 (hSH_sub e.2)).attach.image fun f ↦
            blowUpEdge e.1 (H.card_eq e.1 (hSH_sub e.2)) f.1
              (Hr.card_eq f.1 ((Finset.mem_filter.mp f.2).1))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ e ∈ SH.attach,
          ((Se e.1 (hSH_sub e.2)).attach.image fun f ↦
            blowUpEdge e.1 (H.card_eq e.1 (hSH_sub e.2)) f.1
              (Hr.card_eq f.1 ((Finset.mem_filter.mp f.2).1))).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ SH.attach, (Se e.1 (hSH_sub e.2)).card := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        exact Finset.card_image_le.trans (by rw [Finset.card_attach])
    _ ≤ ∑ _e ∈ SH.attach, maxCliqueSize Hr P :=
        Finset.sum_le_sum fun e _ ↦ hSe_card e.1 (hSH_sub e.2)
    _ = SH.card * maxCliqueSize Hr P := by
        rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    _ ≤ maxCliqueSize H P * maxCliqueSize Hr P := Nat.mul_le_mul_right _ hSH_card

end BlowUp

/-! ### Integer-shift blow-up realization and Definition 4.2 counterexamples -/

section IntBlowUp

/-- Integer-shift blow-up edge `{N * x₁ + y₁, ..., N * x_r + y_r}` in `ℤ`. -/
def intBlowUpEdge (N : ℤ) {r : ℕ} (e f : Finset ℤ) (he : e.card = r) (hf : f.card = r) :
    Finset ℤ :=
  (Finset.univ : Finset (Fin r)).image fun i ↦
    N * e.orderEmbOfFin he i + f.orderEmbOfFin hf i

@[simp, grind =] lemma mem_intBlowUpEdge (N : ℤ) {r : ℕ} (e f : Finset ℤ) (he : e.card = r)
    (hf : f.card = r) {z : ℤ} :
    z ∈ intBlowUpEdge N e f he hf ↔
      ∃ i : Fin r, N * e.orderEmbOfFin he i + f.orderEmbOfFin hf i = z := by
  simp [intBlowUpEdge]

/-- If `x : Fin (r + 1) → ℝ` gives thresholds for `Hr` with `(N : ℝ) > x r - x 0` (`0 < r`), then
`y₁ - y₂ < N` for every pair of vertices `y₁, y₂ ∈ Hr.vertexSet`. -/
theorem forall_sub_lt_of_hasPartiteThresholds {r : ℕ} (_hr : 0 < r) (Hr : OrderedMatching r ℤ)
    {x : Fin ((Composition.ones r).length + 1) → ℝ}
    (hx : HasPartiteThresholds Hr (Composition.ones r) x) {N : ℤ}
    (hN : x ⟨r, by rw [Composition.ones_length]; exact Nat.lt_succ_self r⟩ - x 0 < (N : ℝ)) :
    ∀ y₁ ∈ Hr.vertexSet, ∀ y₂ ∈ Hr.vertexSet, y₁ - y₂ < N := by
  intro y₁ hy₁ y₂ hy₂
  have hy_bounds : ∀ y ∈ Hr.vertexSet, x 0 < (y : ℝ) ∧
      (y : ℝ) < x ⟨r, by rw [Composition.ones_length]; exact Nat.lt_succ_self r⟩ := by
    intro y hy
    rcases Hr.mem_vertexSet.mp hy with ⟨e, he, hye⟩
    obtain ⟨i, hi, _⟩ := existsUnique_slice_of_hasPartiteThresholds hx he hye
    have hmem := (mem_edgeSlice.mp hi).2
    have h0 : (0 : Fin ((Composition.ones r).length + 1)) ≤ i.castSucc := Fin.zero_le _
    have hi_lt : i.1 < r := by simpa [Composition.ones_length] using i.isLt
    have hl : i.succ ≤ ⟨r, by rw [Composition.ones_length]; exact Nat.lt_succ_self r⟩ :=
      Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)
    exact ⟨lt_of_le_of_lt (hx.1.monotone h0) hmem.1, lt_of_lt_of_le hmem.2 (hx.1.monotone hl)⟩
  have h1 := hy_bounds y₁ hy₁
  have h2 := hy_bounds y₂ hy₂
  have hltR : ((y₁ - y₂ : ℤ) : ℝ) < (N : ℝ) := by push_cast; linarith
  exact Int.cast_lt.mp hltR

private lemma intBlowUp_shift_strictMono {r : ℕ} (H Hr : OrderedMatching r ℤ) {N : ℤ}
    (hN : ∀ y₁ ∈ Hr.vertexSet, ∀ y₂ ∈ Hr.vertexSet, y₁ - y₂ < N) :
    ∀ a ∈ (blowUp H Hr).vertexSet, ∀ b ∈ (blowUp H Hr).vertexSet, a < b →
      N * (ofLex a).1 + (ofLex a).2 < N * (ofLex b).1 + (ofLex b).2 := by
  intro a ha b hb hab
  rcases (blowUp H Hr).mem_vertexSet.mp ha with ⟨g₁, hg₁, hpa⟩
  rcases (blowUp H Hr).mem_vertexSet.mp hb with ⟨g₂, hg₂, hpb⟩
  rcases (mem_blowUp_edges H Hr).mp hg₁ with ⟨e₁, he₁, f₁, hf₁, rfl⟩
  rcases (mem_blowUp_edges H Hr).mp hg₂ with ⟨e₂, he₂, f₂, hf₂, rfl⟩
  rcases (mem_blowUpEdge _ _ _ _).mp hpa with ⟨i, rfl⟩
  rcases (mem_blowUpEdge _ _ _ _).mp hpb with ⟨j, rfl⟩
  have hy₁ : f₁.orderEmbOfFin (Hr.card_eq f₁ hf₁) i ∈ Hr.vertexSet :=
    Hr.mem_vertexSet.mpr ⟨f₁, hf₁, Finset.orderEmbOfFin_mem _ _ i⟩
  have hy₂ : f₂.orderEmbOfFin (Hr.card_eq f₂ hf₂) j ∈ Hr.vertexSet :=
    Hr.mem_vertexSet.mpr ⟨f₂, hf₂, Finset.orderEmbOfFin_mem _ _ j⟩
  have hN_pos : 0 < N := by simpa using hN _ hy₁ _ hy₁
  rw [Prod.Lex.toLex_lt_toLex] at hab
  simp only [ofLex_toLex]
  rcases hab with hlt | ⟨heq, hlt_y⟩
  · have hstep : 1 ≤ e₂.orderEmbOfFin (H.card_eq e₂ he₂) j -
        e₁.orderEmbOfFin (H.card_eq e₁ he₁) i := by omega
    have hmul : N ≤ N * (e₂.orderEmbOfFin (H.card_eq e₂ he₂) j -
        e₁.orderEmbOfFin (H.card_eq e₁ he₁) i) := le_mul_of_one_le_right hN_pos.le hstep
    have hsub : N * (e₂.orderEmbOfFin (H.card_eq e₂ he₂) j -
        e₁.orderEmbOfFin (H.card_eq e₁ he₁) i) =
        N * e₂.orderEmbOfFin (H.card_eq e₂ he₂) j -
          N * e₁.orderEmbOfFin (H.card_eq e₁ he₁) i := mul_sub _ _ _
    have hdiff := hN _ hy₁ _ hy₂
    linarith
  · dsimp only at heq hlt_y
    rw [heq]; linarith

/-- The integer-shift blow-up `intBlowUp N H Hr hN : OrderedMatching r ℤ` whenever `N` exceeds all
coordinate differences `y₁ - y₂` (`y₁, y₂ ∈ Hr.vertexSet`), e.g., when `N > x_r - x_0`. -/
def intBlowUp (N : ℤ) {r : ℕ} (H Hr : OrderedMatching r ℤ)
    (hN : ∀ y₁ ∈ Hr.vertexSet, ∀ y₂ ∈ Hr.vertexSet, y₁ - y₂ < N) :
    OrderedMatching r ℤ where
  edges := (H.edges.attach ×ˢ Hr.edges.attach).image fun p ↦
    intBlowUpEdge N p.1.1 p.2.1 (H.card_eq p.1.1 p.1.2) (Hr.card_eq p.2.1 p.2.2)
  edge_card g hg := by
    rcases Finset.mem_image.mp hg with ⟨⟨⟨e, he⟩, ⟨f, hf⟩⟩, _, rfl⟩
    have hinj : Function.Injective (fun i : Fin r ↦
        N * e.orderEmbOfFin (H.card_eq e he) i + f.orderEmbOfFin (Hr.card_eq f hf) i) := by
      intro a b hab
      by_contra hne
      wlog hlt : a < b generalizing a b
      · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have ha : f.orderEmbOfFin (Hr.card_eq f hf) a ∈ Hr.vertexSet :=
        Hr.mem_vertexSet.mpr ⟨f, hf, Finset.orderEmbOfFin_mem _ _ a⟩
      have hb : f.orderEmbOfFin (Hr.card_eq f hf) b ∈ Hr.vertexSet :=
        Hr.mem_vertexSet.mpr ⟨f, hf, Finset.orderEmbOfFin_mem _ _ b⟩
      have hN_pos : 0 < N := by simpa using hN _ ha _ ha
      have h1 := (e.orderEmbOfFin (H.card_eq e he)).strictMono hlt
      have hdiff := hN _ ha _ hb
      have hmul : N ≤ N * (e.orderEmbOfFin (H.card_eq e he) b -
          e.orderEmbOfFin (H.card_eq e he) a) := le_mul_of_one_le_right hN_pos.le (by omega)
      have hsub := mul_sub N (e.orderEmbOfFin (H.card_eq e he) b)
        (e.orderEmbOfFin (H.card_eq e he) a)
      linarith
    rw [intBlowUpEdge, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  pairwise_disjoint g₁ hg₁ g₂ hg₂ hne := by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg₁) with ⟨⟨⟨e₁, he₁⟩, ⟨f₁, hf₁⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg₂) with ⟨⟨⟨e₂, he₂⟩, ⟨f₂, hf₂⟩⟩, _, rfl⟩
    have hpair : e₁ ≠ e₂ ∨ f₁ ≠ f₂ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨rfl, rfl⟩
      exact hne rfl
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases (mem_intBlowUpEdge N _ _ _ _).mp hz₁ with ⟨i, hi⟩
    rcases (mem_intBlowUpEdge N _ _ _ _).mp hz₂ with ⟨j, hj⟩
    have hy₁ : f₁.orderEmbOfFin (Hr.card_eq f₁ hf₁) i ∈ Hr.vertexSet :=
      Hr.mem_vertexSet.mpr ⟨f₁, hf₁, Finset.orderEmbOfFin_mem _ _ i⟩
    have hy₂ : f₂.orderEmbOfFin (Hr.card_eq f₂ hf₂) j ∈ Hr.vertexSet :=
      Hr.mem_vertexSet.mpr ⟨f₂, hf₂, Finset.orderEmbOfFin_mem _ _ j⟩
    have hN1 := hN _ hy₁ _ hy₂
    have hN2 := hN _ hy₂ _ hy₁
    have hN_pos : 0 < N := by simpa using hN _ hy₁ _ hy₁
    have heq_x : e₁.orderEmbOfFin (H.card_eq e₁ he₁) i =
        e₂.orderEmbOfFin (H.card_eq e₂ he₂) j := by
      rcases lt_trichotomy (e₁.orderEmbOfFin (H.card_eq e₁ he₁) i)
          (e₂.orderEmbOfFin (H.card_eq e₂ he₂) j) with hlt | heq | hgt
      · exfalso
        have hmul : N ≤ N * (e₂.orderEmbOfFin (H.card_eq e₂ he₂) j -
            e₁.orderEmbOfFin (H.card_eq e₁ he₁) i) := le_mul_of_one_le_right hN_pos.le (by omega)
        have hsub := mul_sub N (e₂.orderEmbOfFin (H.card_eq e₂ he₂) j)
          (e₁.orderEmbOfFin (H.card_eq e₁ he₁) i)
        linarith
      · exact heq
      · exfalso
        have hmul : N ≤ N * (e₁.orderEmbOfFin (H.card_eq e₁ he₁) i -
            e₂.orderEmbOfFin (H.card_eq e₂ he₂) j) := le_mul_of_one_le_right hN_pos.le (by omega)
        have hsub := mul_sub N (e₁.orderEmbOfFin (H.card_eq e₁ he₁) i)
          (e₂.orderEmbOfFin (H.card_eq e₂ he₂) j)
        linarith
    have he_eq : e₁ = e₂ := by
      by_contra hne_e
      exact Finset.disjoint_left.mp (H.disjoint_of_ne he₁ he₂ hne_e)
        (Finset.orderEmbOfFin_mem _ _ i) (heq_x ▸ Finset.orderEmbOfFin_mem _ _ j)
    subst he_eq
    have hij : i = j := (e₁.orderEmbOfFin (H.card_eq e₁ he₁)).injective heq_x
    subst hij
    have heq_y : f₁.orderEmbOfFin (Hr.card_eq f₁ hf₁) i =
        f₂.orderEmbOfFin (Hr.card_eq f₂ hf₂) i := by linarith
    have hf_eq : f₁ = f₂ := by
      by_contra hne_f
      exact Finset.disjoint_left.mp (Hr.disjoint_of_ne hf₁ hf₂ hne_f)
        (Finset.orderEmbOfFin_mem f₁ (Hr.card_eq f₁ hf₁) i)
        (heq_y.symm ▸ Finset.orderEmbOfFin_mem f₂ (Hr.card_eq f₂ hf₂) i)
    rcases hpair with h | h
    · exact h rfl
    · exact h hf_eq

/-- Under the global shift condition `∀ y₁ y₂ ∈ Hr.vertexSet, y₁ - y₂ < N`, `intBlowUp` is
isomorphic as an ordered matching to `blowUp H Hr`, with equal size and equal `maxCliqueSize`
for every `r`-pattern `P`. -/
theorem intBlowUp_maxCliqueSize_eq (N : ℤ) {r : ℕ} (H Hr : OrderedMatching r ℤ)
    (hN : ∀ y₁ ∈ Hr.vertexSet, ∀ y₂ ∈ Hr.vertexSet, y₁ - y₂ < N) (P : Pattern r) :
    (intBlowUp N H Hr hN).size = H.size * Hr.size ∧
      maxCliqueSize (intBlowUp N H Hr hN) P = maxCliqueSize (blowUp H Hr) P := by
  classical
  let ψ : ℤ ×ₗ ℤ → ℤ := fun p ↦ N * (ofLex p).1 + (ofLex p).2
  have hmono := intBlowUp_shift_strictMono H Hr hN
  have hψ_inj : Set.InjOn ψ ((blowUp H Hr).vertexSet : Set (ℤ ×ₗ ℤ)) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ((hmono a ha b hb hlt).ne hab).elim
    · rfl
    · exact ((hmono b hb a ha hgt).ne hab.symm).elim
  have hmap_edge : ∀ (e : Finset ℤ) (he : e ∈ H.edges) (f : Finset ℤ) (hf : f ∈ Hr.edges),
      (blowUpEdge e (H.card_eq e he) f (Hr.card_eq f hf)).image ψ =
        intBlowUpEdge N e f (H.card_eq e he) (Hr.card_eq f hf) := by
    intro e he f hf
    ext z
    simp only [Finset.mem_image, mem_blowUpEdge, mem_intBlowUpEdge, ψ]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hpat_eq : ∀ (g₁ : Finset (ℤ ×ₗ ℤ)) (hg₁ : g₁ ∈ (blowUp H Hr).edges)
      (g₂ : Finset (ℤ ×ₗ ℤ)) (hg₂ : g₂ ∈ (blowUp H Hr).edges) (hne : g₁ ≠ g₂),
      g₁.image ψ ≠ g₂.image ψ ∧
        edgePairPattern (g₁.image ψ) (g₂.image ψ)
          (by rw [Finset.card_image_of_injOn (hψ_inj.mono fun p hp ↦
              (blowUp H Hr).mem_vertexSet.mpr ⟨g₁, hg₁, hp⟩), (blowUp H Hr).card_eq g₁ hg₁])
          (by rw [Finset.card_image_of_injOn (hψ_inj.mono fun p hp ↦
              (blowUp H Hr).mem_vertexSet.mpr ⟨g₂, hg₂, hp⟩), (blowUp H Hr).card_eq g₂ hg₂])
          (Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
            rcases Finset.mem_image.mp hz₁ with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hz₂ with ⟨q, hq, hqp⟩
            have hpq := hψ_inj ((blowUp H Hr).mem_vertexSet.mpr ⟨g₁, hg₁, hp⟩)
              ((blowUp H Hr).mem_vertexSet.mpr ⟨g₂, hg₂, hq⟩) hqp.symm
            exact Finset.disjoint_left.mp ((blowUp H Hr).disjoint_of_ne hg₁ hg₂ hne) hp
              (hpq ▸ hq)) =
        edgePairPattern g₁ g₂ ((blowUp H Hr).card_eq g₁ hg₁)
          ((blowUp H Hr).card_eq g₂ hg₂) ((blowUp H Hr).disjoint_of_ne hg₁ hg₂ hne) := by
    intro g₁ hg₁ g₂ hg₂ hne
    have hsub1 : g₁ ⊆ (blowUp H Hr).vertexSet := fun p hp ↦
      (blowUp H Hr).mem_vertexSet.mpr ⟨g₁, hg₁, hp⟩
    have hsub2 : g₂ ⊆ (blowUp H Hr).vertexSet := fun p hp ↦
      (blowUp H Hr).mem_vertexSet.mpr ⟨g₂, hg₂, hp⟩
    have hdisj_img : Disjoint (g₁.image ψ) (g₂.image ψ) := by
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rcases Finset.mem_image.mp hz₁ with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨q, hq, hqp⟩
      have hpq := hψ_inj (hsub1 hp) (hsub2 hq) hqp.symm
      exact Finset.disjoint_left.mp ((blowUp H Hr).disjoint_of_ne hg₁ hg₂ hne) hp (hpq ▸ hq)
    refine ⟨fun heq ↦ ?_, edgePairPattern_image ((blowUp H Hr).card_eq g₁ hg₁)
      ((blowUp H Hr).card_eq g₂ hg₂) ((blowUp H Hr).disjoint_of_ne hg₁ hg₂ hne) ψ
      (fun a ha b hb hab ↦ hmono a (Finset.union_subset hsub1 hsub2 ha) b
        (Finset.union_subset hsub1 hsub2 hb) hab) _ _ hdisj_img⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h1 : g₁ = ∅ := Finset.card_eq_zero.mp ((blowUp H Hr).card_eq g₁ hg₁)
      have h2 : g₂ = ∅ := Finset.card_eq_zero.mp ((blowUp H Hr).card_eq g₂ hg₂)
      exact hne (h1.trans h2.symm)
    · rw [heq, Finset.disjoint_self_iff_empty] at hdisj_img
      have hc : (g₂.image ψ).card = r := by
        rw [Finset.card_image_of_injOn (hψ_inj.mono hsub2), (blowUp H Hr).card_eq g₂ hg₂]
      rw [hdisj_img, Finset.card_empty] at hc
      omega
  have hedges_eq : (intBlowUp N H Hr hN).edges =
      (blowUp H Hr).edges.image (fun g ↦ g.image ψ) := by
    ext g'
    simp only [intBlowUp, Finset.mem_image, mem_blowUp_edges]
    constructor
    · rintro ⟨⟨⟨e, he⟩, ⟨f, hf⟩⟩, _, rfl⟩
      exact ⟨blowUpEdge e (H.card_eq e he) f (Hr.card_eq f hf),
        ⟨e, he, f, hf, rfl⟩, hmap_edge e he f hf⟩
    · rintro ⟨g, ⟨e, he, f, hf, rfl⟩, rfl⟩
      exact ⟨⟨⟨e, he⟩, ⟨f, hf⟩⟩, Finset.mem_product.mpr
        ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, (hmap_edge e he f hf).symm⟩
  have hinj_img : Set.InjOn (fun g : Finset (ℤ ×ₗ ℤ) ↦ g.image ψ)
      ((blowUp H Hr).edges : Set (Finset (ℤ ×ₗ ℤ))) := by
    intro g₁ hg₁ g₂ hg₂ heq
    by_contra hne
    exact (hpat_eq g₁ (Finset.mem_coe.mp hg₁) g₂ (Finset.mem_coe.mp hg₂) hne).1 heq
  refine ⟨?_, ?_⟩
  · rw [OrderedMatching.size_eq_card, hedges_eq, Finset.card_image_of_injOn hinj_img,
      ← OrderedMatching.size_eq_card, blowUp_size]
  · apply le_antisymm
    · rw [maxCliqueSize_le_iff]
      intro S' hS'
      let S : Finset (Finset (ℤ ×ₗ ℤ)) :=
        (blowUp H Hr).edges.filter (fun g ↦ g.image ψ ∈ S')
      have himg_S : S.image (fun g ↦ g.image ψ) = S' := by
        ext g'
        simp only [Finset.mem_image, S, Finset.mem_filter]
        constructor
        · rintro ⟨g, ⟨_, hg'⟩, rfl⟩; exact hg'
        · intro hg'
          have hg'_mem : g' ∈ (intBlowUp N H Hr hN).edges := hS'.1 hg'
          rw [hedges_eq, Finset.mem_image] at hg'_mem
          rcases hg'_mem with ⟨g, hg, rfl⟩
          exact ⟨g, ⟨hg, hg'⟩, rfl⟩
      have hS_cl : IsPatternClique (blowUp H Hr) P S := by
        refine isPatternClique_of_forall (Finset.filter_subset _ _) fun g₁ hg₁ g₂ hg₂ hne ↦ ?_
        have hg₁' := (Finset.mem_filter.mp hg₁).1
        have hg₂' := (Finset.mem_filter.mp hg₂).1
        have hp := hpat_eq g₁ hg₁' g₂ hg₂' hne
        have hcl := hS'.pattern_eq (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2 hp.1
        exact hp.2.symm.trans hcl
      rw [← himg_S, Finset.card_image_of_injOn (hinj_img.mono (Finset.filter_subset _ _))]
      exact card_le_maxCliqueSize hS_cl
    · rw [maxCliqueSize_le_iff]
      intro S hS
      let S' : Finset (Finset ℤ) := S.image (fun g ↦ g.image ψ)
      have hS'_cl : IsPatternClique (intBlowUp N H Hr hN) P S' := by
        refine isPatternClique_of_forall ?_ ?_
        · intro g' hg'
          rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
          rw [hedges_eq]
          exact Finset.mem_image_of_mem _ (hS.1 hg)
        · intro g₁' hg₁' g₂' hg₂' hne'
          rcases Finset.mem_image.mp hg₁' with ⟨g₁, hg₁, rfl⟩
          rcases Finset.mem_image.mp hg₂' with ⟨g₂, hg₂, rfl⟩
          have hne : g₁ ≠ g₂ := fun h ↦ hne' (h ▸ rfl)
          have hp := (hpat_eq g₁ (hS.1 hg₁) g₂ (hS.1 hg₂) hne).2
          exact hp.trans (hS.pattern_eq hg₁ hg₂ hne)
      rw [← Finset.card_image_of_injOn (hinj_img.mono hS.1)]
      exact card_le_maxCliqueSize hS'_cl

private lemma not_int_of_open_unit {a b : ℤ} (hab : b = a + 1) {x : ℝ}
    (h1 : (a : ℝ) < x) (h2 : x < (b : ℝ)) (z : ℤ) : x ≠ (z : ℝ) := by
  intro heq
  subst hab
  have hlo : (a : ℝ) < (z : ℝ) := by rw [← heq]; exact h1
  have hhi : (z : ℝ) < ((a + 1 : ℤ) : ℝ) := by rw [← heq]; exact h2
  have h1' := Int.cast_lt.mp hlo
  have h2' := Int.cast_lt.mp hhi
  omega

private def twoEdgeMatching (e₁ e₂ : Finset ℤ) (h₁ : e₁.card = 2) (h₂ : e₂.card = 2)
    (hdisj : Disjoint e₁ e₂) : OrderedMatching 2 ℤ where
  edges := {e₁, e₂}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  pairwise_disjoint a ha b hb hne := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hne rfl).elim

private def singletonPairMatching (a b : ℤ) (hab : a < b) : OrderedMatching 2 ℤ where
  edges := {({a, b} : Finset ℤ)}
  edge_card e he := by
    rw [Finset.mem_singleton] at he; subst he
    exact Finset.card_pair hab.ne
  pairwise_disjoint e₁ he₁ e₂ he₂ hne := by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
    subst he₁; subst he₂; exact (hne rfl).elim

private noncomputable def singletonPairThresholds (a b : ℤ) :
    Fin ((Composition.ones 2).length + 1) → ℝ := fun k ↦
  if k.1 = 0 then (a : ℝ) - (1 : ℝ) / 2
  else if k.1 = 1 then ((a : ℝ) + (b : ℝ)) / 2
  else (b : ℝ) + (1 : ℝ) / 2

private lemma hasPartiteThresholds_singleton_pair {a b : ℤ} (hab : a + 1 < b)
    (hmid_lo : ∃ c : ℤ, (c : ℝ) < ((a : ℝ) + (b : ℝ)) / 2 ∧
      ((a : ℝ) + (b : ℝ)) / 2 < ((c + 1 : ℤ) : ℝ))
    (hx_bounds : (a : ℝ) < ((a : ℝ) + (b : ℝ)) / 2 ∧ ((a : ℝ) + (b : ℝ)) / 2 < (b : ℝ)) :
    HasPartiteThresholds (singletonPairMatching a b (by omega)) (Composition.ones 2)
      (singletonPairThresholds a b) := by
  have hlen2 : (Composition.ones 2).length = 2 := Composition.ones_length 2
  refine ⟨?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    rcases i with ⟨_ | _ | _, hi⟩
    · have h0 : singletonPairThresholds a b (⟨0, hi⟩ : Fin (Composition.ones 2).length).castSucc =
          (a : ℝ) - (1 : ℝ) / 2 := by
        rw [singletonPairThresholds, ite_eq_left (by simp)]
      have h1 : singletonPairThresholds a b (⟨0, hi⟩ : Fin (Composition.ones 2).length).succ =
          ((a : ℝ) + (b : ℝ)) / 2 := by
        rw [singletonPairThresholds, ite_eq_right (by simp), ite_eq_left (by simp)]
      rw [h0, h1]; linarith
    · have h1 : singletonPairThresholds a b (⟨1, hi⟩ : Fin (Composition.ones 2).length).castSucc =
          ((a : ℝ) + (b : ℝ)) / 2 := by
        rw [singletonPairThresholds, ite_eq_right (by simp), ite_eq_left (by simp)]
      have h2 : singletonPairThresholds a b (⟨1, hi⟩ : Fin (Composition.ones 2).length).succ =
          (b : ℝ) + (1 : ℝ) / 2 := by
        rw [singletonPairThresholds, ite_eq_right (by simp),
          ite_eq_right (by simp only [Fin.val_succ]; omega)]
      rw [h1, h2]; linarith
    · exfalso; omega
  · intro i z
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · rw [show singletonPairThresholds a b ⟨0, hi⟩ = (a : ℝ) - (1 : ℝ) / 2 from
        by rw [singletonPairThresholds, ite_eq_left rfl]]
      exact not_int_of_open_unit (a := a - 1) (b := a) (by omega)
        (by push_cast; linarith) (by linarith) z
    · rw [show singletonPairThresholds a b ⟨1, hi⟩ = ((a : ℝ) + (b : ℝ)) / 2 from
        by rw [singletonPairThresholds, ite_eq_right (by simp), ite_eq_left rfl]]
      obtain ⟨c, hc1, hc2⟩ := hmid_lo
      exact not_int_of_open_unit (a := c) (b := c + 1) rfl hc1 hc2 z
    · rw [show singletonPairThresholds a b ⟨2, hi⟩ = (b : ℝ) + (1 : ℝ) / 2 from
        by rw [singletonPairThresholds, ite_eq_right (by simp),
          ite_eq_right (by dsimp only; omega)]]
      exact not_int_of_open_unit (a := b) (b := b + 1) rfl
        (by linarith) (by push_cast; linarith) z
    · exfalso; omega
  · intro e he i
    have he_eq : e = ({a, b} : Finset ℤ) := by simpa [singletonPairMatching] using he
    subst he_eq
    rcases i with ⟨_ | _ | _, hi⟩
    · have h0 : singletonPairThresholds a b (⟨0, hi⟩ : Fin (Composition.ones 2).length).castSucc =
          (a : ℝ) - 1 / 2 := by simp [singletonPairThresholds]
      have h1 : singletonPairThresholds a b (⟨0, hi⟩ : Fin (Composition.ones 2).length).succ =
          ((a : ℝ) + (b : ℝ)) / 2 := by simp [singletonPairThresholds]
      have hs : edgeSlice ({a, b} : Finset ℤ)
          (singletonPairThresholds a b (⟨0, hi⟩ : Fin (Composition.ones 2).length).castSucc)
          (singletonPairThresholds a b (⟨0, hi⟩ : Fin (Composition.ones 2).length).succ) = {a} := by
        rw [h0, h1]
        ext z; simp only [mem_edgeSlice, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, _, h2⟩
          · rfl
          · linarith [hx_bounds.2]
        · rintro rfl; exact ⟨Or.inl rfl, by linarith, hx_bounds.1⟩
      rw [hs, Finset.card_singleton, Composition.ones_blocksFun]
    · have h1 : singletonPairThresholds a b (⟨1, hi⟩ : Fin (Composition.ones 2).length).castSucc =
          ((a : ℝ) + (b : ℝ)) / 2 := by simp [singletonPairThresholds]
      have h2 : singletonPairThresholds a b (⟨1, hi⟩ : Fin (Composition.ones 2).length).succ =
          (b : ℝ) + 1 / 2 := by simp [singletonPairThresholds]
      have hs : edgeSlice ({a, b} : Finset ℤ)
          (singletonPairThresholds a b (⟨1, hi⟩ : Fin (Composition.ones 2).length).castSucc)
          (singletonPairThresholds a b (⟨1, hi⟩ : Fin (Composition.ones 2).length).succ) = {b} := by
        rw [h1, h2]
        ext z; simp only [mem_edgeSlice, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hlo, _⟩
          · linarith [hx_bounds.1]
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hx_bounds.2, by linarith⟩
      rw [hs, Finset.card_singleton, Composition.ones_blocksFun]
    · exfalso; omega

private lemma orderEmbOfFin_pair_eq {a b : ℤ} (hab : a < b)
    (hcard : ({a, b} : Finset ℤ).card = 2) :
    (({a, b} : Finset ℤ).orderEmbOfFin hcard : Fin 2 → ℤ) =
      fun k ↦ if k.1 = 0 then a else b := by
  let f : Fin 2 → ℤ := fun k ↦ if k.1 = 0 then a else b
  have hf_mono : StrictMono f := by
    intro x y hxy
    rcases x with ⟨_ | _ | _, _⟩ <;> rcases y with ⟨_ | _ | _, _⟩ <;>
      first | exact hab | (exfalso; simp only [Fin.lt_def] at hxy; omega)
  refine (Finset.orderEmbOfFin_unique hcard (fun k ↦ ?_) hf_mono).symm
  rcases k with ⟨_ | _ | _, hk⟩
  · simp [f]
  · simp [f]
  · omega

private lemma intBlowUpEdge_pair (N : ℤ) {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ < a₂) (hb : b₁ < b₂)
    (ha_c : ({a₁, a₂} : Finset ℤ).card = 2) (hb_c : ({b₁, b₂} : Finset ℤ).card = 2) :
    intBlowUpEdge N {a₁, a₂} {b₁, b₂} ha_c hb_c = {N * a₁ + b₁, N * a₂ + b₂} := by
  have hembA := orderEmbOfFin_pair_eq ha ha_c
  have hembB := orderEmbOfFin_pair_eq hb hb_c
  ext z
  simp only [mem_intBlowUpEdge, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_ | _ | _, hi⟩, rfl⟩
    · left; rw [hembA, hembB]; simp
    · right; rw [hembA, hembB]; simp
    · omega
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by decide⟩, ?_⟩
      rw [hembA, hembB]; simp
    · refine ⟨⟨1, by decide⟩, ?_⟩
      rw [hembA, hembB]; simp

private def patternABAB : Pattern 2 where
  letter k := decide (k.1 = 0 ∨ k.1 = 2)
  starts_with_A _ := rfl
  count_A := by decide

private lemma edgePairPattern_pair_ABAB {a₁ a₂ b₁ b₂ : ℤ} (h1 : a₁ < b₁) (h2 : b₁ < a₂)
    (h3 : a₂ < b₂) (ha : ({a₁, a₂} : Finset ℤ).card = 2)
    (hb : ({b₁, b₂} : Finset ℤ).card = 2)
    (hdisj : Disjoint ({a₁, a₂} : Finset ℤ) {b₁, b₂}) :
    edgePairPattern {a₁, a₂} {b₁, b₂} ha hb hdisj = patternABAB := by
  have hne_e : ({a₁, a₂} : Finset ℤ).Nonempty := ⟨a₁, by simp⟩
  have hne_f : ({b₁, b₂} : Finset ℤ).Nonempty := ⟨b₁, by simp⟩
  have hmin_e : ({a₁, a₂} : Finset ℤ).min' hne_e = a₁ := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    exact Finset.le_min' _ _ _ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
  have hmin_f : ({b₁, b₂} : Finset ℤ).min' hne_f = b₁ := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    exact Finset.le_min' _ _ _ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
  have hfirst : firstEdge ({a₁, a₂} : Finset ℤ) {b₁, b₂} ha hb = {a₁, a₂} :=
    firstEdge_eq_left ha hb (by decide) (by rw [hmin_e, hmin_f]; omega)
  have hcard : (({a₁, a₂} : Finset ℤ) ∪ {b₁, b₂}).card = 2 * 2 := by
    rw [Finset.card_union_of_disjoint hdisj, ha, hb]
  let f : Fin 4 → ℤ := fun k ↦
    if k.1 = 0 then a₁ else if k.1 = 1 then b₁ else if k.1 = 2 then a₂ else b₂
  have hf_mono : StrictMono f := by
    intro x y hxy
    rcases x with ⟨_ | _ | _ | _ | _, _⟩ <;> rcases y with ⟨_ | _ | _ | _ | _, _⟩ <;>
      simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at * <;>
      first | omega | (exfalso; simp only [Fin.lt_def] at hxy; omega)
  have hemb : ((({a₁, a₂} : Finset ℤ) ∪ {b₁, b₂}).orderEmbOfFin hcard : Fin 4 → ℤ) = f := by
    refine (Finset.orderEmbOfFin_unique hcard (fun k ↦ ?_) hf_mono).symm
    rcases k with ⟨_ | _ | _ | _ | _, hk⟩ <;> simp [f]
  ext k
  rw [edgePairPattern_letter _ _ ha hb hdisj hcard k, hfirst]
  have hk_eq := congr_fun hemb k
  rw [hk_eq]
  rcases k with ⟨_ | _ | _ | _ | _, hk⟩ <;> simp [f, patternABAB] <;> omega

private lemma edgePairPattern_pair_AABB_letter_one {a₁ a₂ b₁ b₂ : ℤ} (h1 : a₁ < a₂)
    (h2 : a₂ < b₁) (h3 : b₁ < b₂) (ha : ({a₁, a₂} : Finset ℤ).card = 2)
    (hb : ({b₁, b₂} : Finset ℤ).card = 2)
    (hdisj : Disjoint ({a₁, a₂} : Finset ℤ) {b₁, b₂}) :
    (edgePairPattern {a₁, a₂} {b₁, b₂} ha hb hdisj).letter ⟨1, by decide⟩ = true := by
  have hne_e : ({a₁, a₂} : Finset ℤ).Nonempty := ⟨a₁, by simp⟩
  have hne_f : ({b₁, b₂} : Finset ℤ).Nonempty := ⟨b₁, by simp⟩
  have hmin_e : ({a₁, a₂} : Finset ℤ).min' hne_e = a₁ := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    exact Finset.le_min' _ _ _ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
  have hmin_f : ({b₁, b₂} : Finset ℤ).min' hne_f = b₁ := by
    apply le_antisymm (Finset.min'_le _ _ (by simp))
    exact Finset.le_min' _ _ _ fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
  have hfirst : firstEdge ({a₁, a₂} : Finset ℤ) {b₁, b₂} ha hb = {a₁, a₂} :=
    firstEdge_eq_left ha hb (by decide) (by rw [hmin_e, hmin_f]; omega)
  have hcard : (({a₁, a₂} : Finset ℤ) ∪ {b₁, b₂}).card = 2 * 2 := by
    rw [Finset.card_union_of_disjoint hdisj, ha, hb]
  let f : Fin 4 → ℤ := fun k ↦
    if k.1 = 0 then a₁ else if k.1 = 1 then a₂ else if k.1 = 2 then b₁ else b₂
  have hf_mono : StrictMono f := by
    intro x y hxy
    rcases x with ⟨_ | _ | _ | _ | _, _⟩ <;> rcases y with ⟨_ | _ | _ | _ | _, _⟩ <;>
      simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at * <;>
      first | omega | (exfalso; simp only [Fin.lt_def] at hxy; omega)
  have hemb : ((({a₁, a₂} : Finset ℤ) ∪ {b₁, b₂}).orderEmbOfFin hcard : Fin 4 → ℤ) = f := by
    refine (Finset.orderEmbOfFin_unique hcard (fun k ↦ ?_) hf_mono).symm
    rcases k with ⟨_ | _ | _ | _ | _, hk⟩ <;> simp [f]
  rw [edgePairPattern_letter _ _ ha hb hdisj hcard ⟨1, by decide⟩, hfirst]
  have hk_eq := congr_fun hemb ⟨1, by decide⟩
  rw [hk_eq]
  simp [f]

/-- Disjointness counterexample for adjacent-threshold blow-up shifts `N > x_i - x_{i-1}`:
for `H = {{1, 2}, {3, 4}}`, `Hr = {{1, 4}}` (2-partite with `x = (1/2, 5/2, 9/2)`), and `N = 3`
(`3 > x_i - x_{i-1} = 2`), the shifted sets `{4, 10}` and `{10, 16}` share vertex `10` and fail
to form an ordered matching. -/
theorem blowUp_local_bound_not_disjoint :
    ∃ (H Hr : OrderedMatching 2 ℤ) (x : Fin ((Composition.ones 2).length + 1) → ℝ) (N : ℤ),
      IsRPartite Hr ∧
      HasPartiteThresholds Hr (Composition.ones 2) x ∧
      (∀ i : Fin 2, x ⟨i.1 + 1, by rw [Composition.ones_length]; omega⟩ -
        x ⟨i.1, by rw [Composition.ones_length]; omega⟩ < (N : ℝ)) ∧
      ∃ (e₁ : Finset ℤ) (he₁ : e₁ ∈ H.edges) (e₂ : Finset ℤ) (he₂ : e₂ ∈ H.edges)
        (f : Finset ℤ) (hf : f ∈ Hr.edges), e₁ ≠ e₂ ∧
        ¬ Disjoint
          (intBlowUpEdge N e₁ f (H.card_eq e₁ he₁) (Hr.card_eq f hf))
          (intBlowUpEdge N e₂ f (H.card_eq e₂ he₂) (Hr.card_eq f hf)) := by
  let H : OrderedMatching 2 ℤ :=
    twoEdgeMatching {1, 2} {3, 4} (by decide) (by decide) (by decide)
  let Hr : OrderedMatching 2 ℤ := singletonPairMatching 1 4 (by omega)
  let x := singletonPairThresholds 1 4
  have hx : HasPartiteThresholds Hr (Composition.ones 2) x :=
    hasPartiteThresholds_singleton_pair (a := 1) (b := 4) (by omega)
      ⟨2, by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨H, Hr, x, 3, (isRPartite_iff_isCompPartite_ones Hr).mpr ⟨x, hx⟩, hx, ?_,
    {1, 2}, by simp [H, twoEdgeMatching], {3, 4}, by simp [H, twoEdgeMatching],
    {1, 4}, by simp [Hr, singletonPairMatching], by decide, ?_⟩
  · intro i
    rcases i with ⟨_ | _ | _, hi⟩
    · simp only [x, singletonPairThresholds, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]; norm_num
    · simp only [x, singletonPairThresholds, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]; norm_num
    · omega
  · rw [intBlowUpEdge_pair 3 (by omega) (by omega), intBlowUpEdge_pair 3 (by omega) (by omega)]
    decide

/-- Pattern-clique counterexample for adjacent-threshold blow-up shifts `N > x_i - x_{i-1}`:
for `H = {{1, 2}, {3, 4}}`, `Hr = {{1, 6}}` (2-partite with `x = (1/2, 7/2, 13/2)`), and `N = 4`
(`4 > x_i - x_{i-1} = 3`), the shifted edges `{5, 14}` and `{13, 22}` are pairwise disjoint
and form a 2-uniform matching `Hbad` of size `H.size * Hr.size`, yet `Hbad` violates the
submultiplicative clique bound (and is not isomorphic to `blowUp H Hr`):
`maxCliqueSize Hbad ABAB = 2 > 1 = maxCliqueSize H ABAB * maxCliqueSize Hr ABAB`. -/
theorem blowUp_local_bound_wrong_pattern :
    ∃ (H Hr Hbad : OrderedMatching 2 ℤ) (x : Fin ((Composition.ones 2).length + 1) → ℝ)
      (N : ℤ) (P : Pattern 2),
      IsRPartite Hr ∧
      HasPartiteThresholds Hr (Composition.ones 2) x ∧
      (∀ i : Fin 2, x ⟨i.1 + 1, by rw [Composition.ones_length]; omega⟩ -
        x ⟨i.1, by rw [Composition.ones_length]; omega⟩ < (N : ℝ)) ∧
      Hbad.edges = (H.edges.attach ×ˢ Hr.edges.attach).image (fun p ↦
        intBlowUpEdge N p.1.1 p.2.1 (H.card_eq p.1.1 p.1.2) (Hr.card_eq p.2.1 p.2.2)) ∧
      Hbad.size = H.size * Hr.size ∧
      maxCliqueSize H P * maxCliqueSize Hr P < maxCliqueSize Hbad P ∧
      maxCliqueSize Hbad P ≠ maxCliqueSize (blowUp H Hr) P := by
  let H : OrderedMatching 2 ℤ :=
    twoEdgeMatching {1, 2} {3, 4} (by decide) (by decide) (by decide)
  let Hr : OrderedMatching 2 ℤ := singletonPairMatching 1 6 (by omega)
  let Hbad : OrderedMatching 2 ℤ :=
    twoEdgeMatching {5, 14} {13, 22} (by decide) (by decide) (by decide)
  let x := singletonPairThresholds 1 6
  have hx : HasPartiteThresholds Hr (Composition.ones 2) x :=
    hasPartiteThresholds_singleton_pair (a := 1) (b := 6) (by omega)
      ⟨3, by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hcl_bad :
      IsPatternClique Hbad patternABAB {({5, 14} : Finset ℤ), ({13, 22} : Finset ℤ)} := by
    refine isPatternClique_of_forall (by simp [Hbad, twoEdgeMatching]) fun e₁ he₁ e₂ he₂ hne ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact edgePairPattern_pair_ABAB (by omega) (by omega) (by omega) _ _ (by decide)
    · rw [edgePairPattern_symm]
      exact edgePairPattern_pair_ABAB (by omega) (by omega) (by omega) _ _ (by decide)
    · exact (hne rfl).elim
  have hbad_ge : 2 ≤ maxCliqueSize Hbad patternABAB := by
    have := card_le_maxCliqueSize hcl_bad
    simpa [Finset.card_pair (by decide : ({5, 14} : Finset ℤ) ≠ {13, 22})] using this
  have hH_le : maxCliqueSize H patternABAB ≤ 1 := by
    rw [maxCliqueSize_le_one_iff]
    intro e he f hf hne hpat
    have hlt1 : (edgePairPattern e f (H.card_eq e he) (H.card_eq f hf)
        (H.disjoint_of_ne he hf hne)).letter ⟨1, by decide⟩ = true := by
      simp only [H, twoEdgeMatching, Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact (hne rfl).elim
      · exact edgePairPattern_pair_AABB_letter_one (by omega) (by omega) (by omega) _ _ (by decide)
      · rw [edgePairPattern_symm]
        exact edgePairPattern_pair_AABB_letter_one (by omega) (by omega) (by omega) _ _ (by decide)
      · exact (hne rfl).elim
    have hfls : patternABAB.letter ⟨1, by decide⟩ = false := by decide
    have hcongr := congrArg (fun q : Pattern 2 ↦ q.letter ⟨1, by decide⟩) hpat
    rw [hlt1, hfls] at hcongr
    exact Bool.noConfusion hcongr
  have hHr_le : maxCliqueSize Hr patternABAB ≤ 1 := by
    rw [maxCliqueSize_le_one_iff]
    intro e he f hf hne
    have he1 : e = {1, 6} := by simpa [Hr, singletonPairMatching] using he
    have hf1 : f = {1, 6} := by simpa [Hr, singletonPairMatching] using hf
    exact (hne (he1.trans hf1.symm)).elim
  have hHr_part : IsRPartite Hr := (isRPartite_iff_isCompPartite_ones Hr).mpr ⟨x, hx⟩
  have hblow_le : maxCliqueSize (blowUp H Hr) patternABAB ≤ 1 := by
    have h1 := maxCliqueSize_blowUp_le H hHr_part patternABAB
    have h2 : maxCliqueSize H patternABAB * maxCliqueSize Hr patternABAB ≤ 1 :=
      Nat.mul_le_mul hH_le hHr_le
    omega
  have hedges_bad : Hbad.edges = (H.edges.attach ×ˢ Hr.edges.attach).image (fun p ↦
      intBlowUpEdge 4 p.1.1 p.2.1 (H.card_eq p.1.1 p.1.2) (Hr.card_eq p.2.1 p.2.2)) := by
    ext g
    rw [Finset.mem_image]
    simp only [Hbad, twoEdgeMatching, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨⟨⟨{1, 2}, by simp [H, twoEdgeMatching]⟩,
            ⟨{1, 6}, by simp [Hr, singletonPairMatching]⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
        rw [intBlowUpEdge_pair 4 (by omega) (by omega)]
        decide
      · refine ⟨⟨⟨{3, 4}, by simp [H, twoEdgeMatching]⟩,
            ⟨{1, 6}, by simp [Hr, singletonPairMatching]⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
        rw [intBlowUpEdge_pair 4 (by omega) (by omega)]
        decide
    · rintro ⟨⟨⟨e, he⟩, ⟨f, hf⟩⟩, _, rfl⟩
      simp only [H, twoEdgeMatching, Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Hr, singletonPairMatching, Finset.mem_singleton] at hf
      rcases hf with rfl
      rcases he with rfl | rfl
      · left; rw [intBlowUpEdge_pair 4 (by omega) (by omega)]; decide
      · right; rw [intBlowUpEdge_pair 4 (by omega) (by omega)]; decide
  refine ⟨H, Hr, Hbad, x, 4, patternABAB, hHr_part, hx, ?_, hedges_bad, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨_ | _ | _, hi⟩
    · simp only [x, singletonPairThresholds, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]; norm_num
    · simp only [x, singletonPairThresholds, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]; norm_num
    · omega
  · simp only [OrderedMatching.size_eq_card, Hbad, H, Hr, twoEdgeMatching, singletonPairMatching]
    decide
  · have hmul : maxCliqueSize H patternABAB * maxCliqueSize Hr patternABAB ≤ 1 :=
      Nat.mul_le_mul hH_le hHr_le
    omega
  · omega

end IntBlowUp

end Papers.arxiv_2309_04813
