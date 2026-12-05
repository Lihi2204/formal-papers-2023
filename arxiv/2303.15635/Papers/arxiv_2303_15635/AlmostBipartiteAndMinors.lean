module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonnegMatrixBounds
public import Papers.arxiv_2303_15635.Definitions

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2303_15635.TemplatePathLemmas

/-!
# Almost-Bipartite Intersecting-Cycle Embeddings and Minor-Free Spectral Extremality

This module establishes the embeddings of intersecting even cycles into the almost-bipartite
templates $K_{a,b}^p$ and $K_{a,b}^m$, derives the resulting structural and spectral-isomorphism
consequences on vertex partitions $(L', R)$ for `(intersectingEvenCycle k)`-free graphs, and
develops the clique-join minor-to-subgraph engine and minor-free spectral Turán consequences from
Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*
(`main.tex`, `arXiv:2303.15635`), under standard Lean axioms.

## Main declarations

- **Almost-bipartite embeddings**:
  - `intersectingEvenCycle_const_two_isContained_kabPathGraph`
  - `intersectingEvenCycle_isContained_kabPathGraph`
  - `intersectingEvenCycle_isContained_kabMatchGraph`
- **Partition structural and spectral corollaries**:
  - `degree_induce_le_one_of_free_const_two`,
    `degree_induce_le_one_and_iso_subgraph_fnkGraph_of_free_const_two`,
    `iso_fnkGraph_of_free_const_two`
  - `card_edgeFinset_induce_le_one_of_free_iec`,
    `card_edgeFinset_induce_le_one_and_iso_snkPlusGraph_of_free_iec`,
    `iso_snkPlusGraph_of_free_iec`
  - `iso_snkGraph_of_card_edgeFinset_induce_eq_zero`
  - `degIn_le_of_notMem_of_free_completeBipartiteGraph`,
    `degIn_le_of_notMem_of_free_intersectingEvenCycle`
- **Clique-join minor-to-subgraph engine and minor-free spectral Turán results**:
  - `disjointCliquesGraph`, `isContained_of_isMinor_join_top_of_adj_trans`
  - `adj_trans_oneEdgeGraph`, `adj_trans_maxMatchingGraph`, `adj_trans_disjointCliquesGraph`
  - `free_of_not_isMinor`, `adjSpectralRadius_le_spexRadius_of_not_isMinor`,
    `adjSpectralRadius_le_of_not_isMinor_of_isSpexExtremal`
  - `not_isMinor_intersectingEvenCycle_snkPlusGraph`,
    `not_isMinor_intersectingEvenCycle_const_two_fnkGraph`,
    `not_isMinor_intersectingEvenCycle_snkGraph`
  - `snkGraph_iso_join_disjointCliquesGraph`, `snkPlusGraph_iso_join_disjointCliquesGraph`,
    `fnkGraph_iso_join_disjointCliquesGraph`
  - `isMinorSpexExtremal_of_iso_join_disjointCliques`,
    `isMinorSpexExtremal_iff_isSpexExtremal_of_iso_join_disjointCliques`

## Source correspondence

Corresponds to `main.tex`:
- Section 4 (`lines 696–703`):
  `intersectingEvenCycle_const_two_isContained_kabPathGraph`,
  `intersectingEvenCycle_isContained_kabPathGraph`,
  `intersectingEvenCycle_isContained_kabMatchGraph`,
  `degree_induce_le_one_and_iso_subgraph_fnkGraph_of_free_const_two`,
  `card_edgeFinset_induce_le_one_and_iso_snkPlusGraph_of_free_iec`,
  `iso_snkGraph_of_card_edgeFinset_induce_eq_zero`,
  `degIn_le_of_notMem_of_free_completeBipartiteGraph`.
- Section 5 (`lines 728–730`): spanning subgraph embeddings and spectral equality upgrades into
  `fnkGraph` and `snkPlusGraph`.
- Section 6 (`lines 744–751, 769–772`):
  - `\label{remark spectral extremal larger than minor-free spectral extremal}`:
    `free_of_not_isMinor`, `adjSpectralRadius_le_spexRadius_of_not_isMinor`,
    `adjSpectralRadius_le_of_not_isMinor_of_isSpexExtremal`.
  - `\label{Sn,k+ is also minor-free}`:
    `not_isMinor_intersectingEvenCycle_snkPlusGraph`,
    `not_isMinor_intersectingEvenCycle_const_two_fnkGraph`.
  - Closing $K_a \vee (K_{b_1} \sqcup \dots \sqcup K_{b_s})$ minor-extremality analysis
    (`lines 769–772`): `disjointCliquesGraph`, `isContained_of_isMinor_join_top_of_adj_trans`,
    `isMinorSpexExtremal_of_iso_join_disjointCliques`,
    `isMinorSpexExtremal_iff_isSpexExtremal_of_iso_join_disjointCliques`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph

/-! ### 1. Intersecting Even Cycles in Almost-Bipartite Graphs -/

section AlmostBipartiteEmbeddings

/-- For `1 ≤ t`, the intersecting 4-cycle graph `intersectingEvenCycle (fun _ : Fin t ↦ 2)` embeds
into `kabPathGraph t (2 * t + 1)`. -/
theorem intersectingEvenCycle_const_two_isContained_kabPathGraph {t : ℕ} (ht : 1 ≤ t) :
    intersectingEvenCycle (fun _ : Fin t ↦ 2) ⊑ kabPathGraph t (2 * t + 1) := by
  let f : Option (Σ _ : Fin t, Fin (2 * 2 - 1)) → Fin t ⊕ Fin (2 * t + 1)
    | none => .inl ⟨0, ht⟩
    | some ⟨i, j⟩ =>
      if i.1 = 0 then .inr ⟨j.1, by have := j.2; omega⟩
      else if j.1 = 1 then .inl i
      else if j.1 = 0 then .inr ⟨2 * i.1 + 1, by have := i.2; omega⟩
      else .inr ⟨2 * i.1 + 2, by have := i.2; omega⟩
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) huv
    · rfl
    · dsimp only [f] at huv; split_ifs at huv
      have hv := congrArg Fin.val (Sum.inl.inj huv); dsimp only at hv; omega
    · dsimp only [f] at huv; split_ifs at huv
      have hv := congrArg Fin.val (Sum.inl.inj huv); dsimp only at hv; omega
    · have hj₁_lt : j₁.1 < 3 := j₁.2; have hj₂_lt : j₂.1 < 3 := j₂.2
      dsimp only [f] at huv
      split_ifs at huv <;> first
        | (have hv := congrArg Fin.val (Sum.inl.inj huv)
           exact congrArg some (Sigma.mk.inj_iff.mpr ⟨Fin.ext hv, heq_of_eq (Fin.ext (by omega))⟩))
        | (have hv := congrArg Fin.val (Sum.inr.inj huv); dsimp only at hv
           exact congrArg some
             (Sigma.mk.inj_iff.mpr ⟨Fin.ext (by omega), heq_of_eq (Fin.ext (by omega))⟩))
  refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
  have hsymm : ∀ {x y : Option (Σ _ : Fin t, Fin (2 * 2 - 1))},
      x = none → (intersectingEvenCycle (fun _ : Fin t ↦ 2)).Adj x y →
      (kabPathGraph t (2 * t + 1)).Adj (f x) (f y) := by
    rintro _ (_ | ⟨i, j⟩) rfl hadj
    · exact False.elim hadj
    · rw [intersectingEvenCycle_adj_none_some] at hadj
      have hj_ne : j.1 ≠ 1 := by rcases hadj.2 with h0 | h2 <;> omega
      dsimp only [f]; split_ifs <;> simp
  rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
  · exact False.elim huv
  · exact hsymm rfl huv
  · exact (hsymm rfl huv.symm).symm
  · rw [intersectingEvenCycle_adj_some_some] at huv
    rcases huv with ⟨rfl, _, hstep⟩
    have hj₁_lt : j₁.1 < 3 := j₁.2
    have hj₂_lt : j₂.1 < 3 := j₂.2
    dsimp only [f]
    by_cases hi : i₁.1 = 0
    · simp only [hi, ↓reduceIte, kabPathGraph_adj_inr_inr]; omega
    · simp only [hi, ↓reduceIte]
      by_cases hj₁1 : j₁.1 = 1
      · have hj₂1 : j₂.1 ≠ 1 := by omega
        simp only [hj₁1, hj₂1, ↓reduceIte]; split_ifs <;> simp
      · have hj₂1 : j₂.1 = 1 := by omega
        simp only [hj₁1, hj₂1, ↓reduceIte]; split_ifs <;> simp

/-- For `∀ i, 2 ≤ k i` and `∃ i₀, 3 ≤ k i₀`, `intersectingEvenCycle k` embeds into
`kabPathGraph (kappaVal k) (kappaVal k + t + 1)`. -/
theorem intersectingEvenCycle_isContained_kabPathGraph {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    intersectingEvenCycle k ⊑ kabPathGraph (kappaVal k) (kappaVal k + t + 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hmax
  have ht : 1 ≤ t := by have := i₀.2; omega
  set κ := kappaVal k with hκ_def
  have hκ : 2 ≤ κ := by
    rw [hκ_def, kappaVal_def]
    exact le_trans (by omega : 2 ≤ k i₀ - 1)
      (Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  let W := Option (Σ i : Fin t, Fin (2 * k i - 1))
  let E := iecEvenPart k
  let O := iecOddPart k
  have hbip := isBipartiteWith_intersectingEvenCycle k
  have hdisj : Disjoint E O := Finset.disjoint_coe.mp hbip.1.disjoint
  have hmem : ∀ w : W, w ∈ E ∨ w ∈ O := fun w ↦ by
    have := hbip.2.symm ▸ Set.mem_univ w; simpa using this
  let v₀ : W := some ⟨i₀, ⟨0, by omega⟩⟩
  let u₁ : W := some ⟨i₀, ⟨1, by omega⟩⟩
  let v₂ : W := some ⟨i₀, ⟨2, by omega⟩⟩
  have hu₁E : u₁ ∈ E := by rw [mem_iecEvenPart]; dsimp [u₁]
  have hv₀O : v₀ ∈ O := by rw [mem_iecOddPart]; dsimp [v₀]
  have hv₂O : v₂ ∈ O := by rw [mem_iecOddPart]; dsimp [v₂]
  have hv₀_ne_v₂ : v₀ ≠ v₂ := fun h ↦ by
    have hv := congrArg (Option.map fun p : Σ i : Fin t, Fin (2 * k i - 1) ↦ p.2.1) h
    simp [v₀, v₂] at hv
  let E' := E.erase u₁
  let O' := (O.erase v₀).erase v₂
  have hE'_card : #E' = κ := by
    rw [Finset.card_erase_of_mem hu₁E, card_iecEvenPart hk, ← hκ_def]; omega
  have hO'_card : #O' = κ + t - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀_ne_v₂.symm, hv₂O⟩),
      Finset.card_erase_of_mem hv₀O, card_iecOddPart hk, ← hκ_def]
    omega
  let eE : E' ≃ Fin κ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE'_card])
  let eO : O' ≃ Fin (κ + t - 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hO'_card])
  have hO'_mem : ∀ {w : W}, w ∉ E → w ≠ v₀ → w ≠ v₂ → w ∈ O' := fun {w} hwE hw0 hw2 ↦
    Finset.mem_erase.mpr ⟨hw2, Finset.mem_erase.mpr ⟨hw0, (hmem w).resolve_left hwE⟩⟩
  let f : W → Fin κ ⊕ Fin (κ + t + 1) := fun w ↦
    if hwE : w ∈ E then
      if hwu : w = u₁ then .inr ⟨1, by omega⟩
      else .inl (eE ⟨w, Finset.mem_erase.mpr ⟨hwu, hwE⟩⟩)
    else if hw0 : w = v₀ then .inr ⟨0, by omega⟩
    else if hw2 : w = v₂ then .inr ⟨2, by omega⟩
    else .inr ⟨3 + (eO ⟨w, hO'_mem hwE hw0 hw2⟩).1, by
      have := (eO ⟨w, hO'_mem hwE hw0 hw2⟩).2; omega⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · by_cases hxu : x = u₁ <;> by_cases hyu : y = u₁
      · exact hxu.trans hyu.symm
      · subst hxu; simp only [f, hu₁E, hyE, hyu, ↓reduceDIte] at hxy; cases hxy
      · subst hyu; simp only [f, hxE, hu₁E, hxu, ↓reduceDIte] at hxy; cases hxy
      · simp only [f, hxE, hyE, hxu, hyu, ↓reduceDIte, Sum.inl.injEq] at hxy
        exact congrArg Subtype.val (eE.injective hxy)
    · by_cases hxu : x = u₁
      · subst hxu; simp only [f, hu₁E, hyE, ↓reduceDIte] at hxy
        split_ifs at hxy <;>
          (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
      · simp only [f, hxE, hyE, hxu, ↓reduceDIte] at hxy; split_ifs at hxy
    · by_cases hyu : y = u₁
      · subst hyu; simp only [f, hxE, hu₁E, ↓reduceDIte] at hxy
        split_ifs at hxy <;>
          (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
      · simp only [f, hxE, hyE, hyu, ↓reduceDIte] at hxy; split_ifs at hxy
    · simp only [f, hxE, hyE, ↓reduceDIte] at hxy
      by_cases hx0 : x = v₀ <;> by_cases hy0 : y = v₀
      · exact hx0.trans hy0.symm
      · simp only [hx0, hy0, ↓reduceDIte] at hxy
        split_ifs at hxy <;>
          (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
      · simp only [hx0, hy0, ↓reduceDIte] at hxy
        split_ifs at hxy <;>
          (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
      · simp only [hx0, hy0, ↓reduceDIte] at hxy
        by_cases hx2 : x = v₂ <;> by_cases hy2 : y = v₂
        · exact hx2.trans hy2.symm
        · simp only [hx2, hy2, ↓reduceDIte] at hxy
          have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega
        · simp only [hx2, hy2, ↓reduceDIte] at hxy
          have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega
        · simp only [hx2, hy2, ↓reduceDIte] at hxy
          have hv := congrArg Fin.val (Sum.inr.inj hxy)
          dsimp only at hv
          have hEq : eO ⟨x, hO'_mem hxE hx0 hx2⟩ = eO ⟨y, hO'_mem hyE hy0 hy2⟩ :=
            Fin.ext (by omega)
          exact congrArg Subtype.val (eO.injective hEq)
  have hu₁_nbhd : ∀ y : W, (intersectingEvenCycle k).Adj u₁ y → y = v₀ ∨ y = v₂ := by
    rintro (_ | ⟨i, j⟩) hadj
    · rw [intersectingEvenCycle_adj_some_none] at hadj
      have h2 := hadj.2; dsimp only [u₁] at h2; omega
    · rw [intersectingEvenCycle_adj_some_some] at hadj
      rcases hadj with ⟨hii, _, hstep⟩
      cases hii
      dsimp only [u₁] at hstep
      rcases hstep with h1 | h1
      · exact Or.inr (congrArg some (congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega))))
      · exact Or.inl (congrArg some (congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega))))
  have hside : ∀ {x y : W}, x ∈ E → y ∈ O → (intersectingEvenCycle k).Adj x y →
      (kabPathGraph κ (κ + t + 1)).Adj (f x) (f y) := by
    intro x y hxE hyO hxy
    have hy_notE : y ∉ E := Finset.disjoint_right.mp hdisj hyO
    by_cases hxu : x = u₁
    · rcases hu₁_nbhd y (hxu ▸ hxy) with rfl | rfl
      · simp [f, hxu, hu₁E, hy_notE]
      · simp [f, hxu, hu₁E, hy_notE, hv₀_ne_v₂.symm]
    · simp only [f, hxE, hxu, hy_notE, ↓reduceDIte]
      split_ifs <;> simp
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩
  rcases hbip.1.mem_of_adj hxy with ⟨hxE, hyO⟩ | ⟨hxO, hyE⟩
  · exact hside hxE hyO hxy
  · exact (hside hyE hxO hxy.symm).symm

/-- For `∀ i, 2 ≤ k i` and `∃ i₀, 3 ≤ k i₀`, `intersectingEvenCycle k` embeds into
`kabMatchGraph (kappaVal k) (kappaVal k + t + 1)`. -/
theorem intersectingEvenCycle_isContained_kabMatchGraph {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀) :
    intersectingEvenCycle k ⊑ kabMatchGraph (kappaVal k) (kappaVal k + t + 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hmax
  have ht : 1 ≤ t := by have := i₀.2; omega
  set κ := kappaVal k with hκ_def
  have hκ : 2 ≤ κ := by
    rw [hκ_def, kappaVal_def]
    exact le_trans (by omega : 2 ≤ k i₀ - 1)
      (Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  let W := Option (Σ i : Fin t, Fin (2 * k i - 1))
  let E := iecEvenPart k
  let O := iecOddPart k
  have hbip := isBipartiteWith_intersectingEvenCycle k
  have hdisj : Disjoint E O := Finset.disjoint_coe.mp hbip.1.disjoint
  have hmem : ∀ w : W, w ∈ E ∨ w ∈ O := fun w ↦ by
    have := hbip.2.symm ▸ Set.mem_univ w; simpa using this
  let v₀ : W := some ⟨i₀, ⟨0, by omega⟩⟩
  let u₁ : W := some ⟨i₀, ⟨1, by omega⟩⟩
  let v₂ : W := some ⟨i₀, ⟨2, by omega⟩⟩
  let u₃ : W := some ⟨i₀, ⟨3, by omega⟩⟩
  let v₄ : W := some ⟨i₀, ⟨4, by omega⟩⟩
  have hu₁E : u₁ ∈ E := by rw [mem_iecEvenPart]; dsimp [u₁]
  have hu₃E : u₃ ∈ E := by rw [mem_iecEvenPart]; dsimp [u₃]
  have hv₀O : v₀ ∈ O := by rw [mem_iecOddPart]; dsimp [v₀]
  have hv₂O : v₂ ∈ O := by rw [mem_iecOddPart]; dsimp [v₂]
  have hv₄O : v₄ ∈ O := by rw [mem_iecOddPart]; dsimp [v₄]
  have hidx : ∀ {a b : ℕ} (ha : a < 2 * k i₀ - 1) (hb : b < 2 * k i₀ - 1),
      (some ⟨i₀, ⟨a, ha⟩⟩ : W) = some ⟨i₀, ⟨b, hb⟩⟩ → a = b := fun _ _ h ↦ by
    have hv := congrArg (Option.map fun p : Σ i : Fin t, Fin (2 * k i - 1) ↦ p.2.1) h
    simpa using hv
  have hu₁_ne_u₃ : u₁ ≠ u₃ := fun h ↦ by have := hidx _ _ h; omega
  have hv₀_ne_v₂ : v₀ ≠ v₂ := fun h ↦ by have := hidx _ _ h; omega
  have hv₀_ne_v₄ : v₀ ≠ v₄ := fun h ↦ by have := hidx _ _ h; omega
  have hv₂_ne_v₄ : v₂ ≠ v₄ := fun h ↦ by have := hidx _ _ h; omega
  let Lset : Finset W := insert v₂ ((E.erase u₁).erase u₃)
  let Rrem : Finset W := ((O.erase v₀).erase v₂).erase v₄
  have hv₂_notE : v₂ ∉ E := Finset.disjoint_right.mp hdisj hv₂O
  have hL_card : #Lset = κ := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hv₂_notE (Finset.erase_subset _ _
      (Finset.erase_subset _ _ h))),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₁_ne_u₃.symm, hu₃E⟩),
      Finset.card_erase_of_mem hu₁E, card_iecEvenPart hk, ← hκ_def]
    omega
  have hR_card : #Rrem = κ + t - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨hv₂_ne_v₄.symm, Finset.mem_erase.mpr ⟨hv₀_ne_v₄.symm, hv₄O⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀_ne_v₂.symm, hv₂O⟩),
      Finset.card_erase_of_mem hv₀O, card_iecOddPart hk, ← hκ_def]
    omega
  let eL : Lset ≃ Fin κ := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])
  let eR : Rrem ≃ Fin (κ + t - 3) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])
  have hRrem_mem : ∀ {w : W}, w ∉ Lset → w ≠ u₁ → w ≠ u₃ → w ≠ v₀ → w ≠ v₄ → w ∈ Rrem :=
    fun {w} hwL hw1 hw3 hw0 hw4 ↦ by
      have hwO : w ∈ O := (hmem w).resolve_left fun hwE ↦
        hwL (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hw3, Finset.mem_erase.mpr ⟨hw1, hwE⟩⟩))
      have hw2 : w ≠ v₂ := fun h ↦ hwL (h ▸ Finset.mem_insert_self _ _)
      exact Finset.mem_erase.mpr ⟨hw4, Finset.mem_erase.mpr
        ⟨hw2, Finset.mem_erase.mpr ⟨hw0, hwO⟩⟩⟩
  let f : W → Fin κ ⊕ Fin (κ + t + 1) := fun w ↦
    if hwL : w ∈ Lset then .inl (eL ⟨w, hwL⟩)
    else if hw1 : w = u₁ then .inr ⟨1, by omega⟩
    else if hw3 : w = u₃ then .inr ⟨2, by omega⟩
    else if hw0 : w = v₀ then .inr ⟨0, by omega⟩
    else if hw4 : w = v₄ then .inr ⟨3, by omega⟩
    else .inr ⟨4 + (eR ⟨w, hRrem_mem hwL hw1 hw3 hw0 hw4⟩).1, by
      have := (eR ⟨w, hRrem_mem hwL hw1 hw3 hw0 hw4⟩).2; omega⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hxL : x ∈ Lset <;> by_cases hyL : y ∈ Lset
    · simp only [f, hxL, hyL, ↓reduceDIte, Sum.inl.injEq] at hxy
      exact congrArg Subtype.val (eL.injective hxy)
    · simp only [f, hxL, hyL, ↓reduceDIte] at hxy; split_ifs at hxy
    · simp only [f, hxL, hyL, ↓reduceDIte] at hxy; split_ifs at hxy
    · simp only [f, hxL, hyL, ↓reduceDIte] at hxy
      by_cases hx1 : x = u₁ <;> by_cases hy1 : y = u₁
      · exact hx1.trans hy1.symm
      · simp only [hx1, hy1, ↓reduceDIte] at hxy
        split_ifs at hxy <;>
          (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
      · simp only [hx1, hy1, ↓reduceDIte] at hxy
        split_ifs at hxy <;>
          (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
      · simp only [hx1, hy1, ↓reduceDIte] at hxy
        by_cases hx3 : x = u₃ <;> by_cases hy3 : y = u₃
        · exact hx3.trans hy3.symm
        · simp only [hx3, hy3, ↓reduceDIte] at hxy
          split_ifs at hxy <;>
            (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
        · simp only [hx3, hy3, ↓reduceDIte] at hxy
          split_ifs at hxy <;>
            (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
        · simp only [hx3, hy3, ↓reduceDIte] at hxy
          by_cases hx0 : x = v₀ <;> by_cases hy0 : y = v₀
          · exact hx0.trans hy0.symm
          · simp only [hx0, hy0, ↓reduceDIte] at hxy
            split_ifs at hxy <;>
              (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
          · simp only [hx0, hy0, ↓reduceDIte] at hxy
            split_ifs at hxy <;>
              (have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega)
          · simp only [hx0, hy0, ↓reduceDIte] at hxy
            by_cases hx4 : x = v₄ <;> by_cases hy4 : y = v₄
            · exact hx4.trans hy4.symm
            · simp only [hx4, hy4, ↓reduceDIte] at hxy
              have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega
            · simp only [hx4, hy4, ↓reduceDIte] at hxy
              have hv := congrArg Fin.val (Sum.inr.inj hxy); dsimp only at hv; omega
            · simp only [hx4, hy4, ↓reduceDIte] at hxy
              have hv := congrArg Fin.val (Sum.inr.inj hxy)
              dsimp only at hv
              have hEq : eR ⟨x, hRrem_mem hxL hx1 hx3 hx0 hx4⟩ =
                  eR ⟨y, hRrem_mem hyL hy1 hy3 hy0 hy4⟩ := Fin.ext (by omega)
              exact congrArg Subtype.val (eR.injective hEq)
  have hnbhd_mid : ∀ {m : ℕ} (hm : m < 2 * k i₀ - 1) (hm0 : m ≠ 0) (hmlast : m + 2 ≠ 2 * k i₀)
      (y : W), (intersectingEvenCycle k).Adj (some ⟨i₀, ⟨m, hm⟩⟩) y →
      y = some ⟨i₀, ⟨m - 1, by omega⟩⟩ ∨ y = some ⟨i₀, ⟨m + 1, by omega⟩⟩ := by
    rintro m hm hm0 hmlast (_ | ⟨i, j⟩) hadj
    · rw [intersectingEvenCycle_adj_some_none] at hadj
      have h2 := hadj.2; dsimp only at h2; omega
    · rw [intersectingEvenCycle_adj_some_some] at hadj
      rcases hadj with ⟨hii, _, hstep⟩
      cases hii
      dsimp only at hstep
      rcases hstep with h1 | h1
      · exact Or.inr (congrArg some (congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega))))
      · exact Or.inl (congrArg some (congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega))))
  have hu₁_notL : u₁ ∉ Lset := by
    simp [Lset, show u₁ ≠ v₂ from fun h ↦ by have := hidx _ _ h; omega]
  have hu₃_notL : u₃ ∉ Lset := by
    simp [Lset, show u₃ ≠ v₂ from fun h ↦ by have := hidx _ _ h; omega]
  have hv₀_notL : v₀ ∉ Lset := fun h ↦ by
    rcases Finset.mem_insert.mp h with hEq | h'
    · exact hv₀_ne_v₂ hEq
    · exact Finset.disjoint_right.mp hdisj hv₀O
        (Finset.erase_subset _ _ (Finset.erase_subset _ _ h'))
  have hv₄_notL : v₄ ∉ Lset := fun h ↦ by
    rcases Finset.mem_insert.mp h with hEq | h'
    · exact hv₂_ne_v₄ hEq.symm
    · exact Finset.disjoint_right.mp hdisj hv₄O
        (Finset.erase_subset _ _ (Finset.erase_subset _ _ h'))
  have hv₂L : v₂ ∈ Lset := Finset.mem_insert_self _ _
  have hside : ∀ {x y : W}, x ∈ E → y ∈ O → (intersectingEvenCycle k).Adj x y →
      (kabMatchGraph κ (κ + t + 1)).Adj (f x) (f y) := by
    intro x y hxE hyO hxy
    have hy_ne_u₁ : y ≠ u₁ := fun h ↦ Finset.disjoint_right.mp hdisj hyO (h ▸ hu₁E)
    have hy_ne_u₃ : y ≠ u₃ := fun h ↦ Finset.disjoint_right.mp hdisj hyO (h ▸ hu₃E)
    by_cases hx1 : x = u₁
    · subst hx1
      rcases hnbhd_mid (by omega) (by omega) (by omega) y hxy with hy | hy
      · have hy0 : y = v₀ := hy
        subst hy0
        simp [f, hu₁_notL, hv₀_notL, hy_ne_u₁, hy_ne_u₃]
      · have hy2 : y = v₂ := hy
        subst hy2
        simp [f, hu₁_notL, hv₂L]
    · by_cases hx3 : x = u₃
      · subst hx3
        rcases hnbhd_mid (by omega) (by omega) (by omega) y hxy with hy | hy
        · have hy2 : y = v₂ := hy
          subst hy2
          simp [f, hu₃_notL, hv₂L, hu₁_ne_u₃.symm]
        · have hy4 : y = v₄ := hy
          subst hy4
          simp [f, hu₃_notL, hv₄_notL, hu₁_ne_u₃.symm, hy_ne_u₁, hy_ne_u₃, hv₀_ne_v₄.symm]
      · have hxL : x ∈ Lset := Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx1, hxE⟩⟩)
        have hy_ne_v₂ : y ≠ v₂ := fun hy2 ↦ by
          rw [hy2] at hxy
          rcases hnbhd_mid (by omega) (by omega) (by omega) x hxy.symm with hx | hx
          · exact hx1 hx
          · exact hx3 hx
        have hy_notL : y ∉ Lset := fun hyL ↦ by
          rcases Finset.mem_insert.mp hyL with hy2 | hyE'
          · exact hy_ne_v₂ hy2
          · exact Finset.disjoint_right.mp hdisj hyO
              (Finset.erase_subset _ _ (Finset.erase_subset _ _ hyE'))
        simp only [f, hxL, hy_notL, ↓reduceDIte]
        split_ifs <;> simp
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩
  rcases hbip.1.mem_of_adj hxy with ⟨hxE, hyO⟩ | ⟨hxO, hyE⟩
  · exact hside hxE hyO hxy
  · exact (hside hyE hxO hxy.symm).symm

end AlmostBipartiteEmbeddings

/-! ### 2. Structural and Spectral Corollaries on Partition `(L', R)` -/

section PartitionCorollaries

private lemma card_coe_set_eq {α : Type*} (s : Finset α) [Fintype (s : Set α)] :
    Fintype.card (s : Set α) = #s := by
  rw [← Fintype.card_coe s]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)

private lemma kabForm_isContained_of_right_prefix {V : Type*} {G : SimpleGraph V}
    {L' R : Finset V} {a b k : ℕ} (hdisj : Disjoint L' R) (hL' : #L' = a)
    (hkb : k ≤ b) (hR : b ≤ #R) (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r)
    {Q : SimpleGraph (Fin b)} (g : Fin k → V) (hg_inj : Function.Injective g)
    (hgR : ∀ i, g i ∈ R)
    (hQ : ∀ u v : Fin b, Q.Adj u v →
      ∃ iu iv : Fin k, u.1 = iu.1 ∧ v.1 = iv.1 ∧ G.Adj (g iu) (g iv)) :
    (⊥ : SimpleGraph (Fin a)).join Q ⊑ G := by
  classical
  let used : Finset V := Finset.univ.image g
  have hused_sub : used ⊆ R := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hgR i
  have hused_card : #used = k := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  let R' := R \ used
  have hR'_card : b - k ≤ #R' := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hused_sub
    dsimp only [R']
    omega
  let eL : Fin a ≃ L' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL'])).symm
  let eR' : Fin #R' ≃ R' := (Fintype.equivFinOfCardEq (Fintype.card_coe R')).symm
  let fR : Fin b → V := fun v ↦
    if hv : v.1 < k then g ⟨v.1, hv⟩
    else (eR' ⟨v.1 - k, by have := v.2; omega⟩).1
  have hfR_mem : ∀ v : Fin b, fR v ∈ R := fun v ↦ by
    dsimp only [fR]; split_ifs with hv
    · exact hgR ⟨v.1, hv⟩
    · exact (Finset.mem_sdiff.mp (eR' _).2).1
  have hfR_inj : Function.Injective fR := by
    intro v₁ v₂ hEq
    dsimp only [fR] at hEq
    by_cases hv₁ : v₁.1 < k <;> by_cases hv₂ : v₂.1 < k
    · simp only [hv₁, hv₂, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val (hg_inj hEq)
      exact Fin.ext hv
    · simp only [hv₁, hv₂, ↓reduceDIte] at hEq
      exfalso
      exact (Finset.mem_sdiff.mp (eR' _).2).2
        (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
    · simp only [hv₁, hv₂, ↓reduceDIte] at hEq
      exfalso
      exact (Finset.mem_sdiff.mp (eR' _).2).2
        (hEq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
    · simp only [hv₁, hv₂, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val (eR'.injective (Subtype.ext hEq))
      dsimp only at hv
      exact Fin.ext (by omega)
  let f : Fin a ⊕ Fin b → V
    | .inl u => (eL u).1
    | .inr v => fR v
  have hf_inj : Function.Injective f := by
    rintro (u₁ | v₁) (u₂ | v₂) hxy
    · exact congrArg Sum.inl (eL.injective (Subtype.ext hxy))
    · dsimp only [f] at hxy
      exact False.elim (Finset.disjoint_left.mp hdisj (eL u₁).2 (by rw [hxy]; exact hfR_mem v₂))
    · dsimp only [f] at hxy
      exact False.elim (Finset.disjoint_left.mp hdisj (eL u₂).2 (by rw [← hxy]; exact hfR_mem v₁))
    · exact congrArg Sum.inr (hfR_inj hxy)
  refine ⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩
  rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
  · exact False.elim hxy
  · exact hLR (eL u₁).1 (eL u₁).2 (fR v₂) (hfR_mem v₂)
  · exact (hLR (eL u₂).1 (eL u₂).2 (fR v₁) (hfR_mem v₁)).symm
  · obtain ⟨iu, iv, hu, hv, hadj⟩ := hQ v₁ v₂ hxy
    have hv₁ : v₁.1 < k := hu ▸ iu.2
    have hv₂ : v₂.1 < k := hv ▸ iv.2
    have hiu : (⟨v₁.1, hv₁⟩ : Fin k) = iu := Fin.ext hu
    have hiv : (⟨v₂.1, hv₂⟩ : Fin k) = iv := Fin.ext hv
    simpa [f, fR, hv₁, hv₂, hiu, hiv] using hadj

private lemma kabPathGraph_isContained_of_two_le_degree_induce {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {a b : ℕ}
    (hdisj : Disjoint L' R) (hL' : #L' = a) (hb3 : 3 ≤ b) (hR : b ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r)
    {r₁ : (R : Set V)} (hdeg : 2 ≤ (G.induce (R : Set V)).degree r₁) :
    kabPathGraph a b ⊑ G := by
  classical
  let GR := G.induce (R : Set V)
  rw [← GR.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨r₀, hr₀_mem, r₂, hr₂_mem, hr₀₂⟩ := Finset.one_lt_card.mp hdeg
  have hadj₀₁ : G.Adj r₀.1 r₁.1 := ((GR.mem_neighborFinset r₁ r₀).mp hr₀_mem).symm
  have hadj₁₂ : G.Adj r₁.1 r₂.1 := (GR.mem_neighborFinset r₁ r₂).mp hr₂_mem
  have hr₀₁ : r₀.1 ≠ r₁.1 := G.ne_of_adj hadj₀₁
  have hr₁₂ : r₁.1 ≠ r₂.1 := G.ne_of_adj hadj₁₂
  have hr₀₂_val : r₀.1 ≠ r₂.1 := fun h ↦ hr₀₂ (Subtype.ext h)
  let g : Fin 3 → V := ![r₀.1, r₁.1, r₂.1]
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [g] at hij ⊢
    all_goals first | exact False.elim (hr₀₁ hij) | exact False.elim (hr₀₁ hij.symm) |
      exact False.elim (hr₀₂_val hij) | exact False.elim (hr₀₂_val hij.symm) |
      exact False.elim (hr₁₂ hij) | exact False.elim (hr₁₂ hij.symm)
  have hgR : ∀ i, g i ∈ R := fun i ↦ by fin_cases i <;> [exact r₀.2; exact r₁.2; exact r₂.2]
  rw [kabPathGraph_def]
  refine kabForm_isContained_of_right_prefix hdisj hL' hb3 hR hLR g hg_inj hgR fun u v huv ↦ ?_
  rw [pathThreeHeadGraph_adj] at huv
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨0, 1, hu, hv, hadj₀₁⟩
  · exact ⟨1, 0, hu, hv, hadj₀₁.symm⟩
  · exact ⟨1, 2, hu, hv, hadj₁₂⟩
  · exact ⟨2, 1, hu, hv, hadj₁₂.symm⟩

private lemma eq_of_degree_le_one_of_adj {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {u v₁ v₂ : W} (hdeg : H.degree u ≤ 1)
    (h₁ : H.Adj u v₁) (h₂ : H.Adj u v₂) : v₁ = v₂ := by
  classical
  by_contra hne
  have hsub : ({v₁, v₂} : Finset W) ⊆ H.neighborFinset u := by
    intro x hx
    rw [H.mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₁
    · exact Finset.mem_singleton.mp hx ▸ h₂
  have hle := (Finset.card_le_card hsub).trans (H.card_neighborFinset_eq_degree u ▸ hdeg)
  rw [Finset.card_pair hne] at hle
  omega

private lemma kabMatchGraph_isContained_of_two_le_edges_of_degree_le_one {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {a b : ℕ}
    (hdisj : Disjoint L' R) (hL' : #L' = a) (hb4 : 4 ≤ b) (hR : b ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r)
    (hdeg : ∀ r : (R : Set V), (G.induce (R : Set V)).degree r ≤ 1)
    (hedges : 2 ≤ (G.induce (R : Set V)).edgeFinset.card) :
    kabMatchGraph a b ⊑ G := by
  classical
  let GR := G.induce (R : Set V)
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ := Finset.one_lt_card.mp hedges
  rcases e₁ with ⟨x₀, x₁⟩
  rcases e₂ with ⟨x₂, x₃⟩
  have hadj₀₁ : GR.Adj x₀ x₁ := GR.mem_edgeFinset.mp he₁
  have hadj₂₃ : GR.Adj x₂ x₃ := GR.mem_edgeFinset.mp he₂
  have hx₀₁ : x₀.1 ≠ x₁.1 := G.ne_of_adj hadj₀₁
  have hx₂₃ : x₂.1 ≠ x₃.1 := G.ne_of_adj hadj₂₃
  have hx₀₂ : x₀.1 ≠ x₂.1 := fun h ↦ by
    have hx₀_eq : x₀ = x₂ := Subtype.ext h; subst hx₀_eq
    exact he₁₂ (congrArg (Sym2.mk x₀ ·) (eq_of_degree_le_one_of_adj (hdeg x₀) hadj₀₁ hadj₂₃))
  have hx₀₃ : x₀.1 ≠ x₃.1 := fun h ↦ by
    have hx₀_eq : x₀ = x₃ := Subtype.ext h; subst hx₀_eq
    have hx₁_eq : x₁ = x₂ := eq_of_degree_le_one_of_adj (hdeg x₀) hadj₀₁ hadj₂₃.symm; subst hx₁_eq
    exact he₁₂ Sym2.eq_swap
  have hx₁₂ : x₁.1 ≠ x₂.1 := fun h ↦ by
    have hx₁_eq : x₁ = x₂ := Subtype.ext h; subst hx₁_eq
    have hx₀_eq : x₀ = x₃ := eq_of_degree_le_one_of_adj (hdeg x₁) hadj₀₁.symm hadj₂₃; subst hx₀_eq
    exact he₁₂ Sym2.eq_swap
  have hx₁₃ : x₁.1 ≠ x₃.1 := fun h ↦ by
    have hx₁_eq : x₁ = x₃ := Subtype.ext h; subst hx₁_eq
    have hx₀_eq : x₀ = x₂ := eq_of_degree_le_one_of_adj (hdeg x₁) hadj₀₁.symm hadj₂₃.symm
    subst hx₀_eq
    exact he₁₂ rfl
  let g : Fin 4 → V := ![x₀.1, x₁.1, x₂.1, x₃.1]
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [g] at hij ⊢
    all_goals first | exact False.elim (hx₀₁ hij) | exact False.elim (hx₀₁ hij.symm) |
      exact False.elim (hx₀₂ hij) | exact False.elim (hx₀₂ hij.symm) |
      exact False.elim (hx₀₃ hij) | exact False.elim (hx₀₃ hij.symm) |
      exact False.elim (hx₁₂ hij) | exact False.elim (hx₁₂ hij.symm) |
      exact False.elim (hx₁₃ hij) | exact False.elim (hx₁₃ hij.symm) |
      exact False.elim (hx₂₃ hij) | exact False.elim (hx₂₃ hij.symm)
  have hgR : ∀ i, g i ∈ R := fun i ↦ by
    fin_cases i <;> [exact x₀.2; exact x₁.2; exact x₂.2; exact x₃.2]
  rw [kabMatchGraph_def]
  refine kabForm_isContained_of_right_prefix hdisj hL' hb4 hR hLR g hg_inj hgR fun u v huv ↦ ?_
  rw [twoK2HeadGraph_adj] at huv
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨0, 1, hu, hv, hadj₀₁⟩
  · exact ⟨1, 0, hu, hv, hadj₀₁.symm⟩
  · exact ⟨2, 3, hu, hv, hadj₂₃⟩
  · exact ⟨3, 2, hu, hv, hadj₂₃.symm⟩

private def equivFinTwoPlusCompl {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (hm : Fintype.card W = m) {x₀ y₀ : W} (hne : x₀ ≠ y₀)
    (e' : ((Finset.univ.erase x₀).erase y₀ : Finset W) ≃ Fin (m - 2)) : W ≃ Fin m := by
  have hm2 : 2 ≤ m := hm ▸ Fintype.one_lt_card_iff.mpr ⟨x₀, y₀, hne⟩
  let S : Finset W := (Finset.univ.erase x₀).erase y₀
  have hnotS : ∀ w : W, w ∉ S ↔ w = x₀ ∨ w = y₀ := fun w ↦ by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, Classical.not_not]
    tauto
  let ePair : {w : W // w ∉ S} ≃ Fin 2 :=
    { toFun := fun u ↦ if u.1 = x₀ then 0 else 1
      invFun := fun i ↦ if i.1 = 0 then ⟨x₀, (hnotS x₀).mpr (Or.inl rfl)⟩
        else ⟨y₀, (hnotS y₀).mpr (Or.inr rfl)⟩
      left_inv := fun u ↦ by
        rcases (hnotS u.1).mp u.2 with hx | hy
        · exact Subtype.ext (by simp [hx])
        · exact Subtype.ext (by simp [hy, hne.symm])
      right_inv := fun i ↦ by fin_cases i <;> [simp; simp [hne.symm]] }
  exact (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumComm _ _).trans
      ((Equiv.sumCongr ePair e').trans
        (finSumFinEquiv.trans (Fin.castOrderIso (by omega : 2 + (m - 2) = m)).toEquiv)))

private lemma equivFinTwoPlusCompl_val_fst {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (hm : Fintype.card W = m) {x₀ y₀ : W} (hne : x₀ ≠ y₀)
    (e' : ((Finset.univ.erase x₀).erase y₀ : Finset W) ≃ Fin (m - 2)) :
    (equivFinTwoPlusCompl hm hne e' x₀).1 = 0 := by
  simp [equivFinTwoPlusCompl]

private lemma equivFinTwoPlusCompl_val_snd {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (hm : Fintype.card W = m) {x₀ y₀ : W} (hne : x₀ ≠ y₀)
    (e' : ((Finset.univ.erase x₀).erase y₀ : Finset W) ≃ Fin (m - 2)) :
    (equivFinTwoPlusCompl hm hne e' y₀).1 = 1 := by
  simp [equivFinTwoPlusCompl, hne.symm]

private lemma equivFinTwoPlusCompl_val_mem {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (hm : Fintype.card W = m) {x₀ y₀ : W} (hne : x₀ ≠ y₀)
    (e' : ((Finset.univ.erase x₀).erase y₀ : Finset W) ≃ Fin (m - 2))
    {w : W} (hw : w ∈ (Finset.univ.erase x₀).erase y₀) :
    (equivFinTwoPlusCompl hm hne e' w).1 = 2 + (e' ⟨w, hw⟩).1 := by
  simp [equivFinTwoPlusCompl, hw]

private lemma exists_equiv_maxMatchingGraph_of_degree_le_one :
    ∀ (m : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = m → (∀ w : W, H.degree w ≤ 1) →
      ∃ e : W ≃ Fin m, ∀ x y : W, H.Adj x y → (maxMatchingGraph m).Adj (e x) (e y) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W _ H _ hm hdeg
    classical
    by_cases hex : ∃ x y : W, H.Adj x y
    · obtain ⟨x₀, y₀, hxy₀⟩ := hex
      have hne : x₀ ≠ y₀ := H.ne_of_adj hxy₀
      have hm2 : 2 ≤ m := hm ▸ Fintype.one_lt_card_iff.mpr ⟨x₀, y₀, hne⟩
      let S : Finset W := (Finset.univ.erase x₀).erase y₀
      have hS_card : #S = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm]
        omega
      let H' := H.induce (S : Set W)
      have hdeg' : ∀ u : (S : Set W), H'.degree u ≤ 1 := fun u ↦ by
        rw [← H'.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card_of_injOn Subtype.val
          (fun v hv ↦ (H.mem_neighborFinset u.1 v.1).mpr ((H'.mem_neighborFinset u v).mp hv))
          (fun _ _ _ _ h ↦ Subtype.ext h)) ?_
        rw [H.card_neighborFinset_eq_degree]
        exact hdeg u.1
      obtain ⟨e', he'⟩ := ih (m - 2) (by omega) H' (by rw [card_coe_set_eq, hS_card]) hdeg'
      let e := equivFinTwoPlusCompl hm hne e'
      refine ⟨e, fun a b hab ↦ ?_⟩
      by_cases ha0 : a = x₀
      · subst ha0
        have hb : b = y₀ := eq_of_degree_le_one_of_adj (hdeg a) hab hxy₀
        subst hb
        rw [maxMatchingGraph_adj]
        refine ⟨?_, e.injective.ne hne⟩
        rw [equivFinTwoPlusCompl_val_fst, equivFinTwoPlusCompl_val_snd]
      · by_cases ha1 : a = y₀
        · subst ha1
          have hb : b = x₀ := eq_of_degree_le_one_of_adj (hdeg a) hab hxy₀.symm
          subst hb
          rw [maxMatchingGraph_adj]
          refine ⟨?_, e.injective.ne hne.symm⟩
          rw [equivFinTwoPlusCompl_val_snd, equivFinTwoPlusCompl_val_fst]
        · by_cases hb0 : b = x₀
          · subst hb0
            exact False.elim (ha1 (eq_of_degree_le_one_of_adj (hdeg b) hab.symm hxy₀))
          · by_cases hb1 : b = y₀
            · subst hb1
              exact False.elim (ha0 (eq_of_degree_le_one_of_adj (hdeg b) hab.symm hxy₀.symm))
            · have haS : a ∈ S := Finset.mem_erase.mpr
                ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩
              have hbS : b ∈ S := Finset.mem_erase.mpr
                ⟨hb1, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩
              have hmatch := he' ⟨a, haS⟩ ⟨b, hbS⟩ hab
              rw [maxMatchingGraph_adj] at hmatch ⊢
              refine ⟨?_, e.injective.ne (H.ne_of_adj hab)⟩
              rw [equivFinTwoPlusCompl_val_mem hm hne e' haS,
                equivFinTwoPlusCompl_val_mem hm hne e' hbS]
              have := hmatch.1
              omega
    · push Not at hex
      exact ⟨Fintype.equivFinOfCardEq hm, fun x y hxy ↦ False.elim (hex x y hxy)⟩

private lemma exists_equiv_oneEdgeGraph_of_card_edgeFinset_le_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m : ℕ} (hm : Fintype.card W = m)
    (hedges : H.edgeFinset.card ≤ 1) :
    ∃ e : W ≃ Fin m, ∀ x y : W, H.Adj x y → (oneEdgeGraph m).Adj (e x) (e y) := by
  classical
  by_cases hex : ∃ x y : W, H.Adj x y
  · obtain ⟨x₀, y₀, hxy₀⟩ := hex
    have hne : x₀ ≠ y₀ := H.ne_of_adj hxy₀
    let S : Finset W := (Finset.univ.erase x₀).erase y₀
    have hS_card : #S = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm]
      omega
    let e' : S ≃ Fin (m - 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])
    let e := equivFinTwoPlusCompl hm hne e'
    refine ⟨e, fun a b hab ↦ ?_⟩
    have heq : s(a, b) = s(x₀, y₀) :=
      Finset.card_le_one.mp hedges s(a, b) (H.mem_edgeFinset.mpr hab)
        s(x₀, y₀) (H.mem_edgeFinset.mpr hxy₀)
    rw [oneEdgeGraph_adj]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨equivFinTwoPlusCompl_val_fst hm hne e', equivFinTwoPlusCompl_val_snd hm hne e'⟩
    · exact Or.inr ⟨equivFinTwoPlusCompl_val_snd hm hne e', equivFinTwoPlusCompl_val_fst hm hne e'⟩
  · push Not at hex
    exact ⟨Fintype.equivFinOfCardEq hm, fun x y hxy ↦ False.elim (hex x y hxy)⟩

private lemma exists_equiv_join_top_of_disjoint_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L' R : Finset V} {k : ℕ} (hL' : #L' = k)
    (hdisj : Disjoint L' R) (hcov : L' ∪ R = Finset.univ)
    {Q : SimpleGraph (Fin (Fintype.card V - k))}
    (eR : (R : Set V) ≃ Fin (Fintype.card V - k))
    (hQ : ∀ x y : (R : Set V), (G.induce (R : Set V)).Adj x y → Q.Adj (eR x) (eR y)) :
    ∃ e : V ≃ Fin k ⊕ Fin (Fintype.card V - k),
      ∀ x y : V, G.Adj x y → ((⊤ : SimpleGraph (Fin k)).join Q).Adj (e x) (e y) := by
  have hnotL : ∀ v : V, v ∉ L' ↔ v ∈ (R : Set V) := fun v ↦ by
    have hv : v ∈ L' ∨ v ∈ R := Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ v)
    exact ⟨fun hn ↦ Finset.mem_coe.mpr (hv.resolve_left hn),
      fun hr hl ↦ Finset.disjoint_left.mp hdisj hl (Finset.mem_coe.mp hr)⟩
  let eL : L' ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL'])
  let e : V ≃ Fin k ⊕ Fin (Fintype.card V - k) :=
    { toFun := fun v ↦ if hv : v ∈ L' then .inl (eL ⟨v, hv⟩) else .inr (eR ⟨v, (hnotL v).mp hv⟩)
      invFun := fun s ↦ match s with
        | .inl a => (eL.symm a).1
        | .inr b => (eR.symm b).1
      left_inv := fun v ↦ by
        by_cases hv : v ∈ L' <;> simp [hv]
      right_inv := fun s ↦ by
        rcases s with a | b
        · simp [(eL.symm a).2]
        · have hb : (eR.symm b).1 ∉ L' := (hnotL _).mpr (eR.symm b).2
          simp [hb] }
  refine ⟨e, fun x y hxy ↦ ?_⟩
  have hne : x ≠ y := G.ne_of_adj hxy
  by_cases hxL : x ∈ L' <;> by_cases hyL : y ∈ L'
  · have hsub_ne : (⟨x, hxL⟩ : L') ≠ ⟨y, hyL⟩ := fun h ↦ hne (congrArg Subtype.val h)
    simpa [e, hxL, hyL] using eL.injective.ne hsub_ne
  · simp [e, hxL, hyL]
  · simp [e, hxL, hyL]
  · simpa [e, hxL, hyL] using hQ ⟨x, (hnotL x).mp hxL⟩ ⟨y, (hnotL y).mp hyL⟩ hxy

private lemma iso_of_equiv_adj_of_connected {V U : Type*} [Fintype V] [Fintype U]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph U} [DecidableRel T.Adj]
    (hconn : T.Connected) (e : V ≃ U) (hsub : ∀ x y, G.Adj x y → T.Adj (e x) (e y))
    (hspec : T.adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g T) := by
  classical
  let G' : SimpleGraph U := G.map e.toEmbedding
  have hiso : G ≃g G' := Iso.map e G
  have hle : G' ≤ T := by
    intro u v huv
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := huv
    exact hsub x y hxy
  have hspec' : G'.adjSpectralRadius = T.adjSpectralRadius := by
    refine le_antisymm (adjSpectralRadius_mono hle) ?_
    have heq : G.adjSpectralRadius = G'.adjSpectralRadius := hiso.adjSpectralRadius_eq
    linarith
  have hEq : G' = T := (hconn.adjSpectralRadius_eq_iff_eq_of_le_right hle).mp hspec'
  exact ⟨hEq ▸ hiso⟩

/-- If `1 ≤ t`, `(intersectingEvenCycle (fun _ : Fin t ↦ 2)).Free G`, `Disjoint L' R`, `#L' = t`,
`2 * t + 1 ≤ #R`, and every vertex of `L'` is adjacent to every vertex of `R`, then every vertex
of `G.induce (R : Set V)` has degree at most `1`. -/
theorem degree_induce_le_one_of_free_const_two {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ} (ht : 1 ≤ t)
    (hfree : (intersectingEvenCycle (fun _ : Fin t ↦ 2)).Free G)
    (hdisj : Disjoint L' R) (hL' : #L' = t) (hR : 2 * t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r) (r : (R : Set V)) :
    (G.induce (R : Set V)).degree r ≤ 1 := by
  by_contra! hgt
  have hkab : kabPathGraph t (2 * t + 1) ⊑ G :=
    kabPathGraph_isContained_of_two_le_degree_induce hdisj hL' (by omega) hR hLR hgt
  exact hfree ((intersectingEvenCycle_const_two_isContained_kabPathGraph ht).trans hkab)

/-- Under the hypotheses of `degree_induce_le_one_of_free_const_two`, every vertex in
`G.induce (R : Set V)` has degree at most `1`, a covering partition `L' ∪ R = Finset.univ` embeds
`G` as a spanning subgraph of `fnkGraph (Fintype.card V) t`, and
`(fnkGraph (Fintype.card V) t).adjSpectralRadius ≤ G.adjSpectralRadius` upgrades this embedding to
`Nonempty (G ≃g fnkGraph (Fintype.card V) t)`. -/
theorem degree_induce_le_one_and_iso_subgraph_fnkGraph_of_free_const_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ}
    (ht : 1 ≤ t) (hfree : (intersectingEvenCycle (fun _ : Fin t ↦ 2)).Free G)
    (hdisj : Disjoint L' R) (hL' : #L' = t) (hR : 2 * t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r) :
    (∀ r : (R : Set V), (G.induce (R : Set V)).degree r ≤ 1) ∧
    (L' ∪ R = Finset.univ →
      ∃ e : V ≃ Fin t ⊕ Fin (Fintype.card V - t),
        ∀ x y, G.Adj x y → (fnkGraph (Fintype.card V) t).Adj (e x) (e y)) ∧
    (L' ∪ R = Finset.univ →
      (fnkGraph (Fintype.card V) t).adjSpectralRadius ≤ G.adjSpectralRadius →
      Nonempty (G ≃g fnkGraph (Fintype.card V) t)) := by
  have hdeg : ∀ r : (R : Set V), (G.induce (R : Set V)).degree r ≤ 1 :=
    degree_induce_le_one_of_free_const_two ht hfree hdisj hL' hR hLR
  have hemb : L' ∪ R = Finset.univ →
      ∃ e : V ≃ Fin t ⊕ Fin (Fintype.card V - t),
        ∀ x y, G.Adj x y → (fnkGraph (Fintype.card V) t).Adj (e x) (e y) := by
    intro hcov
    have hcardR : Fintype.card (R : Set V) = Fintype.card V - t := by
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hcov, Finset.card_univ, hL'] at hu
      rw [card_coe_set_eq]
      omega
    obtain ⟨eR, heR⟩ := exists_equiv_maxMatchingGraph_of_degree_le_one
      (Fintype.card V - t) (G.induce (R : Set V)) hcardR hdeg
    rw [fnkGraph_def]
    exact exists_equiv_join_top_of_disjoint_cover hL' hdisj hcov eR heR
  refine ⟨hdeg, hemb, fun hcov hspec ↦ ?_⟩
  obtain ⟨e, he⟩ := hemb hcov
  exact iso_of_equiv_adj_of_connected (connected_fnkGraph ht) e he hspec

/-- Direct spectral-isomorphism form of
`degree_induce_le_one_and_iso_subgraph_fnkGraph_of_free_const_two` when `L' ∪ R = Finset.univ`. -/
theorem iso_fnkGraph_of_free_const_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ} (ht : 1 ≤ t)
    (hfree : (intersectingEvenCycle (fun _ : Fin t ↦ 2)).Free G)
    (hdisj : Disjoint L' R) (hcov : L' ∪ R = Finset.univ) (hL' : #L' = t) (hR : 2 * t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r)
    (hspec : (fnkGraph (Fintype.card V) t).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g fnkGraph (Fintype.card V) t) :=
  (degree_induce_le_one_and_iso_subgraph_fnkGraph_of_free_const_two
    ht hfree hdisj hL' hR hLR).2.2 hcov hspec

/-- If `∀ i, 2 ≤ k i`, `∃ i₀, 3 ≤ k i₀`, `(intersectingEvenCycle k).Free G`, `Disjoint L' R`,
`#L' = kappaVal k`, `kappaVal k + t + 1 ≤ #R`, and every vertex of `L'` is adjacent to every
vertex of `R`, then `G.induce (R : Set V)` has at most `1` edge. -/
theorem card_edgeFinset_induce_le_one_of_free_iec {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀)
    (hfree : (intersectingEvenCycle k).Free G)
    (hdisj : Disjoint L' R) (hL' : #L' = kappaVal k) (hR : kappaVal k + t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r) :
    (G.induce (R : Set V)).edgeFinset.card ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := hmax
  have ht : 1 ≤ t := by have := i₀.2; omega
  have hκ : 2 ≤ kappaVal k := by
    rw [kappaVal_def]
    exact le_trans (by omega : 2 ≤ k i₀ - 1)
      (Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hdeg : ∀ r : (R : Set V), (G.induce (R : Set V)).degree r ≤ 1 := by
    intro r
    by_contra! hgt
    have hkab := kabPathGraph_isContained_of_two_le_degree_induce hdisj hL'
      (by omega : 3 ≤ kappaVal k + t + 1) hR hLR hgt
    exact hfree ((intersectingEvenCycle_isContained_kabPathGraph hk ⟨i₀, hi₀⟩).trans hkab)
  by_contra! hedges
  have hkabm := kabMatchGraph_isContained_of_two_le_edges_of_degree_le_one hdisj hL'
    (by omega : 4 ≤ kappaVal k + t + 1) hR hLR hdeg hedges
  exact hfree ((intersectingEvenCycle_isContained_kabMatchGraph hk ⟨i₀, hi₀⟩).trans hkabm)

/-- Under the hypotheses of `card_edgeFinset_induce_le_one_of_free_iec`, `G.induce (R : Set V)`
has at most `1` edge, a covering partition `L' ∪ R = Finset.univ` embeds `G` as a spanning
subgraph of `snkPlusGraph (Fintype.card V) (kappaVal k)`, and
`(snkPlusGraph (Fintype.card V) (kappaVal k)).adjSpectralRadius ≤ G.adjSpectralRadius` upgrades
this embedding to `Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k))`. -/
theorem card_edgeFinset_induce_le_one_and_iso_snkPlusGraph_of_free_iec {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ}
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀)
    (hfree : (intersectingEvenCycle k).Free G)
    (hdisj : Disjoint L' R) (hL' : #L' = kappaVal k) (hR : kappaVal k + t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r) :
    (G.induce (R : Set V)).edgeFinset.card ≤ 1 ∧
    (L' ∪ R = Finset.univ →
      ∃ e : V ≃ Fin (kappaVal k) ⊕ Fin (Fintype.card V - kappaVal k),
        ∀ x y, G.Adj x y → (snkPlusGraph (Fintype.card V) (kappaVal k)).Adj (e x) (e y)) ∧
    (L' ∪ R = Finset.univ →
      (snkPlusGraph (Fintype.card V) (kappaVal k)).adjSpectralRadius ≤ G.adjSpectralRadius →
      Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k))) := by
  have hedges : (G.induce (R : Set V)).edgeFinset.card ≤ 1 :=
    card_edgeFinset_induce_le_one_of_free_iec hk hmax hfree hdisj hL' hR hLR
  obtain ⟨i₀, hi₀⟩ := hmax
  have hκ1 : 1 ≤ kappaVal k := by
    rw [kappaVal_def]
    exact le_trans (by omega : 1 ≤ k i₀ - 1)
      (Finset.single_le_sum (f := fun i ↦ k i - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hemb : L' ∪ R = Finset.univ →
      ∃ e : V ≃ Fin (kappaVal k) ⊕ Fin (Fintype.card V - kappaVal k),
        ∀ x y, G.Adj x y → (snkPlusGraph (Fintype.card V) (kappaVal k)).Adj (e x) (e y) := by
    intro hcov
    have hcardR : Fintype.card (R : Set V) = Fintype.card V - kappaVal k := by
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hcov, Finset.card_univ, hL'] at hu
      rw [card_coe_set_eq]
      omega
    obtain ⟨eR, heR⟩ := exists_equiv_oneEdgeGraph_of_card_edgeFinset_le_one
      (G.induce (R : Set V)) hcardR hedges
    rw [snkPlusGraph_def]
    exact exists_equiv_join_top_of_disjoint_cover hL' hdisj hcov eR heR
  refine ⟨hedges, hemb, fun hcov hspec ↦ ?_⟩
  obtain ⟨e, he⟩ := hemb hcov
  exact iso_of_equiv_adj_of_connected (connected_snkPlusGraph hκ1) e he hspec

/-- Direct spectral-isomorphism form of
`card_edgeFinset_induce_le_one_and_iso_snkPlusGraph_of_free_iec` when `L' ∪ R = Finset.univ`. -/
theorem iso_snkPlusGraph_of_free_iec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hmax : ∃ i₀, 3 ≤ k i₀)
    (hfree : (intersectingEvenCycle k).Free G)
    (hdisj : Disjoint L' R) (hcov : L' ∪ R = Finset.univ)
    (hL' : #L' = kappaVal k) (hR : kappaVal k + t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r)
    (hspec : (snkPlusGraph (Fintype.card V) (kappaVal k)).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    Nonempty (G ≃g snkPlusGraph (Fintype.card V) (kappaVal k)) :=
  (card_edgeFinset_induce_le_one_and_iso_snkPlusGraph_of_free_iec
    hk hmax hfree hdisj hL' hR hLR).2.2 hcov hspec

/-- If `1 ≤ κ`, `#L' = κ`, `Disjoint L' R`, `L' ∪ R = Finset.univ`,
`(G.induce (R : Set V)).edgeFinset.card = 0`, and
`(snkGraph (Fintype.card V) κ).adjSpectralRadius ≤ G.adjSpectralRadius`, then
`Nonempty (G ≃g snkGraph (Fintype.card V) κ)`. -/
theorem iso_snkGraph_of_card_edgeFinset_induce_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {κ : ℕ}
    (hκ : 1 ≤ κ) (hL' : #L' = κ) (hdisj : Disjoint L' R) (hcov : L' ∪ R = Finset.univ)
    (hR0 : (G.induce (R : Set V)).edgeFinset.card = 0)
    (hspec : (snkGraph (Fintype.card V) κ).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g snkGraph (Fintype.card V) κ) := by
  have hcardR : Fintype.card (R : Set V) = Fintype.card V - κ := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hcov, Finset.card_univ, hL'] at hu
    rw [card_coe_set_eq]
    omega
  let eR : (R : Set V) ≃ Fin (Fintype.card V - κ) := Fintype.equivFinOfCardEq hcardR
  have hbot : ∀ x y : (R : Set V), (G.induce (R : Set V)).Adj x y →
      (⊥ : SimpleGraph (Fin (Fintype.card V - κ))).Adj (eR x) (eR y) := by
    intro x y hxy
    have hmem : s(x, y) ∈ (G.induce (R : Set V)).edgeFinset :=
      (G.induce (R : Set V)).mem_edgeFinset.mpr hxy
    rw [Finset.card_eq_zero.mp hR0] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨e, he⟩ := exists_equiv_join_top_of_disjoint_cover hL' hdisj hcov eR hbot
  rw [← snkGraph_def] at he
  exact iso_of_equiv_adj_of_connected (connected_snkGraph hκ) e he hspec

/-- If `#L' = κ`, `Disjoint L' R`, every vertex of `L'` is adjacent to every vertex of `R`,
`v ∉ L' ∪ R`, and `(completeBipartiteGraph (Fin (κ + 1)) (Fin (κ + t))).Free G`, then
`degIn G R v ≤ κ + t - 1`. -/
theorem degIn_le_of_notMem_of_free_completeBipartiteGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {κ t : ℕ}
    (hL' : #L' = κ) (hdisj : Disjoint L' R) (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r)
    {v : V} (hv : v ∉ L' ∪ R)
    (hfree : (completeBipartiteGraph (Fin (κ + 1)) (Fin (κ + t))).Free G) :
    degIn G R v ≤ κ + t - 1 := by
  rcases Nat.eq_zero_or_pos (κ + t) with hkt0 | hkt_pos
  · have hκ0 : κ = 0 := by omega
    have ht0 : t = 0 := by omega
    subst hκ0 ht0
    exfalso
    refine hfree ⟨⟨fun x ↦ match x with | .inl _ => v | .inr b => b.elim0, ?_⟩, ?_⟩
    · rintro (a₁ | b₁) (a₂ | b₂) hadj
      · simp at hadj
      · exact b₂.elim0
      · exact b₁.elim0
      · exact b₁.elim0
    · rintro (a₁ | b₁) (a₂ | b₂) _
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · exact b₂.elim0
      · exact b₁.elim0
      · exact b₁.elim0
  · by_contra! hgt
    rw [degIn_def] at hgt
    let N := R ∩ G.neighborFinset v
    have hN_card : κ + t ≤ #N := by dsimp [N]; omega
    have hvL : v ∉ L' := fun h ↦ hv (Finset.mem_union_left R h)
    have hvR : v ∉ R := fun h ↦ hv (Finset.mem_union_right L' h)
    let A := insert v L'
    have hA_card : #A = κ + 1 := by rw [Finset.card_insert_of_notMem hvL, hL']
    have hAN_disj : Disjoint A N := by
      rw [Finset.disjoint_left]
      intro a ha haN
      have haR : a ∈ R := (Finset.mem_inter.mp haN).1
      rcases Finset.mem_insert.mp ha with rfl | haL
      · exact hvR haR
      · exact Finset.disjoint_left.mp hdisj haL haR
    let eA : Fin (κ + 1) ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
    let eN : Fin #N ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
    let f : Fin (κ + 1) ⊕ Fin (κ + t) → V
      | .inl i => (eA i).1
      | .inr j => (eN ⟨j.1, by have := j.2; omega⟩).1
    have hf_inj : Function.Injective f := by
      rintro (i₁ | j₁) (i₂ | j₂) hxy
      · exact congrArg Sum.inl (eA.injective (Subtype.ext hxy))
      · dsimp only [f] at hxy
        exact False.elim (Finset.disjoint_left.mp hAN_disj (eA i₁).2 (by rw [hxy]; exact (eN _).2))
      · dsimp only [f] at hxy
        exact False.elim (Finset.disjoint_left.mp hAN_disj (eA i₂).2
          (by rw [← hxy]; exact (eN _).2))
      · have hEq := congrArg Fin.val (eN.injective (Subtype.ext hxy))
        exact congrArg Sum.inr (Fin.ext hEq)
    have hAN_adj : ∀ i : Fin (κ + 1), ∀ j : Fin (κ + t), G.Adj (f (.inl i)) (f (.inr j)) := by
      intro i j
      dsimp only [f]
      have hjN := (eN ⟨j.1, by have := j.2; omega⟩).2
      obtain ⟨hjR, hjnb⟩ := Finset.mem_inter.mp hjN
      rcases Finset.mem_insert.mp (eA i).2 with ha | haL
      · rw [ha]; exact (G.mem_neighborFinset v _).mp hjnb
      · exact hLR _ haL _ hjR
    refine hfree ⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
    · simp at hxy
    · exact hAN_adj i₁ j₂
    · exact (hAN_adj i₂ j₁).symm
    · simp at hxy

/-- Corollary of `degIn_le_of_notMem_of_free_completeBipartiteGraph` for
`(intersectingEvenCycle k)`-free graphs (`∀ i, 2 ≤ k i`). -/
theorem degIn_le_of_notMem_of_free_intersectingEvenCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L' R : Finset V} {t : ℕ} {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hL' : #L' = kappaVal k) (hdisj : Disjoint L' R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r) {v : V} (hv : v ∉ L' ∪ R)
    (hfree : (intersectingEvenCycle k).Free G) :
    degIn G R v ≤ kappaVal k + t - 1 :=
  degIn_le_of_notMem_of_free_completeBipartiteGraph hL' hdisj hLR hv fun hcont ↦
    hfree ((intersectingEvenCycle_isContained_completeBipartiteGraph hk).trans hcont)

end PartitionCorollaries

/-! ### 3. Clique-Join Minor-to-Subgraph Engine and Minor-Free Spectral Turán Theory -/

section CliqueJoinMinors

/-- Disjoint union of complete graphs $K_{b_1} \sqcup \dots \sqcup K_{b_s}$ on
`Σ i : Fin s, Fin (b i)`. -/
@[expose]
def disjointCliquesGraph {s : ℕ} (b : Fin s → ℕ) : SimpleGraph (Σ i : Fin s, Fin (b i)) where
  Adj p q := p.1 = q.1 ∧ p ≠ q
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

theorem disjointCliquesGraph_def {s : ℕ} (b : Fin s → ℕ) :
    (disjointCliquesGraph b).Adj = fun p q ↦ p.1 = q.1 ∧ p ≠ q :=
  rfl

/-- Decidability of adjacency in `disjointCliquesGraph`. -/
instance instDecidableRelDisjointCliquesGraphAdj {s : ℕ} (b : Fin s → ℕ) :
    DecidableRel (disjointCliquesGraph b).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ p ≠ q))

@[simp, grind =]
theorem disjointCliquesGraph_adj {s : ℕ} {b : Fin s → ℕ} {p q : Σ i : Fin s, Fin (b i)} :
    (disjointCliquesGraph b).Adj p q ↔ p.1 = q.1 ∧ p ≠ q :=
  Iff.rfl

private lemma eq_or_adj_of_walk_inr {X Y : Type*} {Q : SimpleGraph Y}
    (htrans : ∀ x y z : Y, Q.Adj x y → Q.Adj y z → x = z ∨ Q.Adj x z)
    {S : Set (X ⊕ Y)} (hS : ∀ x : X, Sum.inl x ∉ S) :
    ∀ {u v : S}, (((⊤ : SimpleGraph X).join Q).induce S).Walk u v →
      ∀ {a b : Y}, u.1 = .inr a → v.1 = .inr b → a = b ∨ Q.Adj a b
  | _, _, .nil, _, _, hu, hv => Or.inl (Sum.inr.inj (hu.symm.trans hv))
  | u, _, .cons (v := z) hadj q, a, b, hu, hv => by
    rcases hz : z.1 with x | c
    · exact False.elim (hS x (hz ▸ z.2))
    · have hadj_ac : Q.Adj a c := by
        change ((⊤ : SimpleGraph X).join Q).Adj u.1 z.1 at hadj
        rw [hu, hz] at hadj
        exact hadj
      rcases eq_or_adj_of_walk_inr htrans hS q hz hv with rfl | hadj_cb
      · exact Or.inr hadj_ac
      · exact htrans a c b hadj_ac hadj_cb

/-- Whenever `Q` is transitive up to equality (`Q.Adj x y → Q.Adj y z → x = z ∨ Q.Adj x z`),
every minor `H` of `(⊤ : SimpleGraph X).join Q` embeds as a subgraph into
`(⊤ : SimpleGraph X).join Q`. -/
theorem isContained_of_isMinor_join_top_of_adj_trans {X Y W : Type*} {Q : SimpleGraph Y}
    (htrans : ∀ x y z : Y, Q.Adj x y → Q.Adj y z → x = z ∨ Q.Adj x z) {H : SimpleGraph W}
    (hminor : H.IsMinor ((⊤ : SimpleGraph X).join Q)) :
    H ⊑ (⊤ : SimpleGraph X).join Q := by
  classical
  rw [isMinor_iff] at hminor
  obtain ⟨B, hB⟩ := hminor
  let G := (⊤ : SimpleGraph X).join Q
  let f : W → X ⊕ Y := fun w ↦
    if hex : ∃ x : X, Sum.inl x ∈ B w then Sum.inl hex.choose else (hB.nonempty w).some
  have hf_mem : ∀ w : W, f w ∈ B w := fun w ↦ by
    dsimp only [f]
    split_ifs with hex
    · exact hex.choose_spec
    · exact (hB.nonempty w).some_mem
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem w₁) (heq ▸ hf_mem w₂)
  have hno_inl : ∀ {w : W} {y : Y}, f w = .inr y → ∀ x : X, Sum.inl x ∉ B w := by
    intro w y hfw x hx
    have hex : ∃ x' : X, Sum.inl x' ∈ B w := ⟨x, hx⟩
    simp [f, hex] at hfw
  refine ⟨⟨f, fun {w₁ w₂} hadj ↦ ?_⟩, hf_inj⟩
  have hf_ne : f w₁ ≠ f w₂ := hf_inj.ne (H.ne_of_adj hadj)
  rcases h1 : f w₁ with x₁ | y₁ <;> rcases h2 : f w₂ with x₂ | y₂
  · rw [h1, h2] at hf_ne
    exact Sum.inl_injective.ne_iff.mp hf_ne
  · trivial
  · trivial
  · have hy_ne : y₁ ≠ y₂ := by rw [h1, h2] at hf_ne; exact Sum.inr_injective.ne_iff.mp hf_ne
    have hno₁ : ∀ x : X, Sum.inl x ∉ B w₁ := hno_inl h1
    have hno₂ : ∀ x : X, Sum.inl x ∉ B w₂ := hno_inl h2
    obtain ⟨z₁, hz₁, z₂, hz₂, hadj_z⟩ := hB.exists_adj hadj
    rcases h1z : z₁ with x | u₁
    · exact False.elim (hno₁ x (h1z ▸ hz₁))
    · rcases h2z : z₂ with x | u₂
      · exact False.elim (hno₂ x (h2z ▸ hz₂))
      · rw [h1z, h2z] at hadj_z
        have hadj_u : Q.Adj u₁ u₂ := hadj_z
        obtain ⟨p₁⟩ := (hB.connected w₁).preconnected ⟨f w₁, hf_mem w₁⟩ ⟨.inr u₁, h1z ▸ hz₁⟩
        obtain ⟨p₂⟩ := (hB.connected w₂).preconnected ⟨.inr u₂, h2z ▸ hz₂⟩ ⟨f w₂, hf_mem w₂⟩
        have hr₁ : y₁ = u₁ ∨ Q.Adj y₁ u₁ := eq_or_adj_of_walk_inr htrans hno₁ p₁ h1 rfl
        have hr₂ : u₂ = y₂ ∨ Q.Adj u₂ y₂ := eq_or_adj_of_walk_inr htrans hno₂ p₂ rfl h2
        have hr₁₂ : y₁ = u₂ ∨ Q.Adj y₁ u₂ := by
          rcases hr₁ with rfl | h_yu
          · exact Or.inr hadj_u
          · exact htrans y₁ u₁ u₂ h_yu hadj_u
        have hr_tot : y₁ = y₂ ∨ Q.Adj y₁ y₂ := by
          rcases hr₂ with rfl | h_uy
          · exact hr₁₂
          · rcases hr₁₂ with rfl | h_yu₂
            · exact Or.inr h_uy
            · exact htrans y₁ u₂ y₂ h_yu₂ h_uy
        exact hr_tot.resolve_left hy_ne

/-- Adjacency in `oneEdgeGraph m` is transitive up to equality. -/
theorem adj_trans_oneEdgeGraph (m : ℕ) (x y z : Fin m)
    (hxy : (oneEdgeGraph m).Adj x y) (hyz : (oneEdgeGraph m).Adj y z) :
    x = z ∨ (oneEdgeGraph m).Adj x z := by
  rw [oneEdgeGraph_adj] at hxy hyz
  exact Or.inl (Fin.ext (by rcases hxy with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hyz with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))

/-- Adjacency in `maxMatchingGraph m` is transitive up to equality. -/
theorem adj_trans_maxMatchingGraph (m : ℕ) (x y z : Fin m)
    (hxy : (maxMatchingGraph m).Adj x y) (hyz : (maxMatchingGraph m).Adj y z) :
    x = z ∨ (maxMatchingGraph m).Adj x z := by
  rw [maxMatchingGraph_adj] at hxy hyz ⊢
  by_cases hxz : x = z
  · exact Or.inl hxz
  · exact Or.inr ⟨hxy.1.trans hyz.1, hxz⟩

/-- Adjacency in `disjointCliquesGraph b` is transitive up to equality. -/
theorem adj_trans_disjointCliquesGraph {s : ℕ} (b : Fin s → ℕ)
    (x y z : Σ i : Fin s, Fin (b i))
    (hxy : (disjointCliquesGraph b).Adj x y) (hyz : (disjointCliquesGraph b).Adj y z) :
    x = z ∨ (disjointCliquesGraph b).Adj x z := by
  rw [disjointCliquesGraph_adj] at hxy hyz ⊢
  by_cases hxz : x = z
  · exact Or.inl hxz
  · exact Or.inr ⟨hxy.1.trans hyz.1, hxz⟩

/-- Every minor of `snkGraph n k` is isomorphic to a subgraph of `snkGraph n k`. -/
theorem isContained_of_isMinor_snkGraph {W : Type*} {H : SimpleGraph W} {n k : ℕ}
    (h : H.IsMinor (snkGraph n k)) : H ⊑ snkGraph n k := by
  rw [snkGraph_def] at h ⊢
  exact isContained_of_isMinor_join_top_of_adj_trans (fun _ _ _ hxy _ ↦ False.elim hxy) h

/-- Every minor of `snkPlusGraph n k` is isomorphic to a subgraph of `snkPlusGraph n k`. -/
theorem isContained_of_isMinor_snkPlusGraph {W : Type*} {H : SimpleGraph W} {n k : ℕ}
    (h : H.IsMinor (snkPlusGraph n k)) : H ⊑ snkPlusGraph n k := by
  rw [snkPlusGraph_def] at h ⊢
  exact isContained_of_isMinor_join_top_of_adj_trans (adj_trans_oneEdgeGraph (n - k)) h

/-- Every minor of `fnkGraph n k` is isomorphic to a subgraph of `fnkGraph n k`. -/
theorem isContained_of_isMinor_fnkGraph {W : Type*} {H : SimpleGraph W} {n k : ℕ}
    (h : H.IsMinor (fnkGraph n k)) : H ⊑ fnkGraph n k := by
  rw [fnkGraph_def] at h ⊢
  exact isContained_of_isMinor_join_top_of_adj_trans (adj_trans_maxMatchingGraph (n - k)) h

/-- Every minor of `(⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)` embeds as a subgraph
into `(⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)`. -/
theorem isContained_of_isMinor_join_disjointCliquesGraph {W : Type*} {H : SimpleGraph W}
    {a s : ℕ} {b : Fin s → ℕ}
    (h : H.IsMinor ((⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b))) :
    H ⊑ (⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b) :=
  isContained_of_isMinor_join_top_of_adj_trans (adj_trans_disjointCliquesGraph b) h

/-- Every `H`-minor-free graph is `H`-free. -/
theorem free_of_not_isMinor {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ¬ H.IsMinor G) : H.Free G :=
  mt IsContained.isMinor h

/-- Any `H`-minor-free finite graph `G` is `H`-free and satisfies
`G.adjSpectralRadius ≤ spexRadius (Fintype.card V) H`. -/
theorem adjSpectralRadius_le_spexRadius_of_not_isMinor {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} (h : ¬ H.IsMinor G) :
    H.Free G ∧ G.adjSpectralRadius ≤ spexRadius (Fintype.card V) H :=
  ⟨free_of_not_isMinor h, adjSpectralRadius_le_spexRadius (free_of_not_isMinor h) rfl⟩

/-- If `G` is `H`-minor-free and `G₀` is spectrally `H`-extremal of the same order, then
`G.adjSpectralRadius ≤ G₀.adjSpectralRadius`. -/
theorem adjSpectralRadius_le_of_not_isMinor_of_isSpexExtremal {V V₀ W : Type*}
    [Fintype V] [Fintype V₀] {G : SimpleGraph V} [DecidableRel G.Adj]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {H : SimpleGraph W}
    (hminor : ¬ H.IsMinor G) (hspex : G₀.IsSpexExtremal H)
    (hcard : Fintype.card V = Fintype.card V₀) :
    G.adjSpectralRadius ≤ G₀.adjSpectralRadius := by
  have h1 := (adjSpectralRadius_le_spexRadius_of_not_isMinor hminor).2
  have h2 := ((isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius G₀ H).mp hspex).2
  rw [hcard, ← h2] at h1
  exact h1

/-- For `1 ≤ t` and `∀ i, 2 ≤ k i`, `snkPlusGraph n (kappaVal k)` is
`(intersectingEvenCycle k)`-minor-free for every `n : ℕ`. -/
theorem not_isMinor_intersectingEvenCycle_snkPlusGraph {t : ℕ} {k : Fin t → ℕ} (n : ℕ)
    (ht : 1 ≤ t) (hk : ∀ i, 2 ≤ k i) :
    ¬ (intersectingEvenCycle k).IsMinor (snkPlusGraph n (kappaVal k)) :=
  fun h ↦ free_intersectingEvenCycle_snkPlusGraph n ht hk (isContained_of_isMinor_snkPlusGraph h)

/-- For `1 ≤ t`, `fnkGraph n t` is `(intersectingEvenCycle (fun _ : Fin t ↦ 2))`-minor-free for
every `n : ℕ`. -/
theorem not_isMinor_intersectingEvenCycle_const_two_fnkGraph (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ¬ (intersectingEvenCycle (fun _ : Fin t ↦ 2)).IsMinor (fnkGraph n t) :=
  fun h ↦ free_intersectingEvenCycle_fnkGraph_const_two n ht (isContained_of_isMinor_fnkGraph h)

/-- For `1 ≤ t` and `∀ i, 2 ≤ k i`, `snkGraph n (kappaVal k)` is
`(intersectingEvenCycle k)`-minor-free for every `n : ℕ`. -/
theorem not_isMinor_intersectingEvenCycle_snkGraph {t : ℕ} {k : Fin t → ℕ} (n : ℕ)
    (ht : 1 ≤ t) (hk : ∀ i, 2 ≤ k i) :
    ¬ (intersectingEvenCycle k).IsMinor (snkGraph n (kappaVal k)) :=
  fun h ↦ free_intersectingEvenCycle_snkGraph n ht hk (isContained_of_isMinor_snkGraph h)

private def joinTopIsoOfRightIso {X Y Z : Type*} {Q₁ : SimpleGraph Y} {Q₂ : SimpleGraph Z}
    (e : Q₁ ≃g Q₂) : (⊤ : SimpleGraph X).join Q₁ ≃g (⊤ : SimpleGraph X).join Q₂ where
  toEquiv := (Equiv.refl X).sumCongr e.toEquiv
  map_rel_iff' := by
    rintro (x₁ | y₁) (x₂ | y₂)
    · simp
    · simp
    · simp
    · simpa [join_adj] using e.map_rel_iff

private def botIsoDisjointCliquesOnes (m : ℕ) :
    (⊥ : SimpleGraph (Fin m)) ≃g disjointCliquesGraph (fun _ : Fin m ↦ 1) where
  toEquiv :=
    { toFun := fun i ↦ ⟨i, 0⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, r⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by have := r.2; omega))) }
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, disjointCliquesGraph_adj, bot_adj, iff_false, not_and]
    intro hEq hne
    subst hEq
    exact hne rfl

/-- `snkGraph n k` is isomorphic to `(⊤ : SimpleGraph (Fin k)).join (disjointCliquesGraph _)`
with `n - k` cliques of size `1`. -/
theorem snkGraph_iso_join_disjointCliquesGraph (n k : ℕ) :
    Nonempty (snkGraph n k ≃g
      (⊤ : SimpleGraph (Fin k)).join (disjointCliquesGraph (fun _ : Fin (n - k) ↦ 1))) := by
  rw [snkGraph_def]
  exact ⟨joinTopIsoOfRightIso (botIsoDisjointCliquesOnes (n - k))⟩

private lemma oneEdgeGraphIsoDisjointCliques (m : ℕ) :
    ∃ (s : ℕ) (b : Fin s → ℕ), Nonempty (oneEdgeGraph m ≃g disjointCliquesGraph b) := by
  by_cases hm : 2 ≤ m
  · let s := m - 1
    let b : Fin s → ℕ := fun i ↦ if i.1 = 0 then 2 else 1
    let toF : Fin m → Σ i : Fin s, Fin (b i) := fun j ↦
      if hj : j.1 < 2 then ⟨⟨0, by omega⟩, ⟨j.1, by simp [b, hj]⟩⟩
      else ⟨⟨j.1 - 1, by have := j.2; omega⟩, ⟨0, by dsimp only [b]; split_ifs <;> omega⟩⟩
    let e : Fin m ≃ Σ i : Fin s, Fin (b i) :=
      { toFun := toF
        invFun := fun p ↦
          if hp : p.1.1 = 0 then
            ⟨p.2.1, by have hr := p.2.2; simp only [b, hp, ↓reduceIte] at hr; omega⟩
          else
            ⟨p.1.1 + 1, by have := p.1.2; omega⟩
        left_inv := fun j ↦ by
          by_cases hj : j.1 < 2
          · have htoF : toF j = ⟨⟨0, by omega⟩, ⟨j.1, by simp [b, hj]⟩⟩ := by
              dsimp only [toF]; simp only [hj, ↓reduceDIte]
            rw [htoF]; simp
          · have hn0 : j.1 - 1 ≠ 0 := by omega
            have htoF : toF j = ⟨⟨j.1 - 1, by have := j.2; omega⟩,
                ⟨0, by dsimp only [b]; split_ifs <;> omega⟩⟩ := by
              dsimp only [toF]; simp only [hj, ↓reduceDIte]
            rw [htoF]; simp only [hn0, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨i, r⟩ ↦ by
          by_cases hi : i.1 = 0
          · have hr : r.1 < 2 := by have h := r.2; simp only [b, hi, ↓reduceIte] at h; exact h
            have hi0 : (⟨0, by omega⟩ : Fin s) = i := Fin.ext hi.symm
            simp only [hi, ↓reduceDIte, toF, hr]
            exact Sigma.ext hi0 (Fin.heq_ext_iff (congrArg b hi0) |>.mpr rfl)
          · have hr : r.1 = 0 := by have h := r.2; simp only [b, hi, ↓reduceIte] at h; omega
            have hge : ¬ i.1 + 1 < 2 := by omega
            simp only [hi, ↓reduceDIte, toF, hge]
            have hii : (⟨i.1 + 1 - 1, by have := i.2; omega⟩ : Fin s) = i :=
              Fin.ext (by dsimp only; omega)
            exact Sigma.ext hii (Fin.heq_ext_iff (congrArg b hii) |>.mpr hr.symm) }
    refine ⟨s, b, ⟨⟨e, fun {j₁ j₂} ↦ ?_⟩⟩⟩
    rw [disjointCliquesGraph_adj, oneEdgeGraph_adj]
    change (toF j₁).1 = (toF j₂).1 ∧ toF j₁ ≠ toF j₂ ↔ _
    dsimp only [toF]
    by_cases hj₁ : j₁.1 < 2 <;> by_cases hj₂ : j₂.1 < 2
    · simp only [hj₁, hj₂, ↓reduceDIte, true_and, ne_eq, Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq]
      omega
    · simp only [hj₁, hj₂, ↓reduceDIte]
      exact ⟨fun ⟨hEq, _⟩ ↦ by have := congrArg Fin.val hEq; dsimp only at this; omega,
        fun h ↦ by omega⟩
    · simp only [hj₁, hj₂, ↓reduceDIte]
      exact ⟨fun ⟨hEq, _⟩ ↦ by have := congrArg Fin.val hEq; dsimp only at this; omega,
        fun h ↦ by omega⟩
    · simp only [hj₁, hj₂, ↓reduceDIte]
      exact ⟨fun ⟨hEq, hne⟩ ↦ False.elim (hne (Sigma.ext hEq
        (Fin.heq_ext_iff (congrArg b hEq) |>.mpr rfl))), fun h ↦ by omega⟩
  · refine ⟨m, fun _ ↦ 1, ⟨?_⟩⟩
    have iso0 : oneEdgeGraph m ≃g (⊥ : SimpleGraph (Fin m)) :=
      { toEquiv := Equiv.refl (Fin m)
        map_rel_iff' := fun {i j} ↦ by
          simp only [Equiv.refl_apply, bot_adj, oneEdgeGraph_adj]
          have hi := i.2; have hj := j.2
          exact ⟨False.elim, fun h ↦ by omega⟩ }
    exact iso0.trans (botIsoDisjointCliquesOnes m)

/-- Every `snkPlusGraph n k` is isomorphic to a clique-join
`(⊤ : SimpleGraph (Fin k)).join (disjointCliquesGraph b)`. -/
theorem snkPlusGraph_iso_join_disjointCliquesGraph (n k : ℕ) :
    ∃ (s : ℕ) (b : Fin s → ℕ),
      Nonempty (snkPlusGraph n k ≃g (⊤ : SimpleGraph (Fin k)).join (disjointCliquesGraph b)) := by
  obtain ⟨s, b, ⟨iso⟩⟩ := oneEdgeGraphIsoDisjointCliques (n - k)
  rw [snkPlusGraph_def]
  exact ⟨s, b, ⟨joinTopIsoOfRightIso iso⟩⟩

private lemma maxMatchingGraphIsoDisjointCliques (m : ℕ) :
    ∃ (s : ℕ) (b : Fin s → ℕ), Nonempty (maxMatchingGraph m ≃g disjointCliquesGraph b) := by
  let s := m / 2 + m % 2
  let b : Fin s → ℕ := fun i ↦ if i.1 < m / 2 then 2 else 1
  let e : Fin m ≃ Σ i : Fin s, Fin (b i) :=
    { toFun := fun j ↦
        ⟨⟨j.1 / 2, by have := j.2; omega⟩,
         ⟨if j.1 / 2 < m / 2 then j.1 % 2 else 0, by dsimp only [b]; split_ifs <;> omega⟩⟩
      invFun := fun p ↦
        ⟨2 * p.1.1 + p.2.1, by
          have hi := p.1.2; have hr := p.2.2
          dsimp only [s, b] at hi hr
          split_ifs at hr <;> omega⟩
      left_inv := fun j ↦ by
        have := j.2; refine Fin.ext ?_; dsimp only; split_ifs <;> omega
      right_inv := fun ⟨i, r⟩ ↦ by
        have hi := i.2; have hr := r.2
        dsimp only [s, b] at hi hr
        have hdiv : (2 * i.1 + r.1) / 2 = i.1 := by split_ifs at hr <;> omega
        refine Sigma.ext (Fin.ext hdiv) (Fin.heq_ext_iff (congrArg b (Fin.ext hdiv)) |>.mpr ?_)
        dsimp only; split_ifs at hr ⊢ <;> omega }
  refine ⟨s, b, ⟨⟨e, fun {j₁ j₂} ↦ ?_⟩⟩⟩
  rw [disjointCliquesGraph_adj, maxMatchingGraph_adj]
  exact ⟨fun ⟨hEq, hne⟩ ↦ ⟨congrArg Fin.val hEq, fun hj ↦ hne (congrArg e hj)⟩,
    fun ⟨hdiv, hne⟩ ↦ ⟨Fin.ext hdiv, e.injective.ne hne⟩⟩

/-- Every `fnkGraph n k` is isomorphic to a clique-join
`(⊤ : SimpleGraph (Fin k)).join (disjointCliquesGraph b)`. -/
theorem fnkGraph_iso_join_disjointCliquesGraph (n k : ℕ) :
    ∃ (s : ℕ) (b : Fin s → ℕ),
      Nonempty (fnkGraph n k ≃g (⊤ : SimpleGraph (Fin k)).join (disjointCliquesGraph b)) := by
  obtain ⟨s, b, ⟨iso⟩⟩ := maxMatchingGraphIsoDisjointCliques (n - k)
  rw [fnkGraph_def]
  exact ⟨s, b, ⟨joinTopIsoOfRightIso iso⟩⟩

/-- If `G₀` is isomorphic to `(⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)` and
`G₀.IsSpexExtremal H`, then `G₀` is `H`-minor-free, `G₀.IsMinorSpexExtremal H`, and every
`H`-minor-extremal graph `G` of the same vertex count is also `H`-extremal (`G.IsSpexExtremal H`).
-/
theorem isMinorSpexExtremal_of_iso_join_disjointCliques {V₀ W : Type*} [Fintype V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {H : SimpleGraph W}
    {a s : ℕ} {b : Fin s → ℕ}
    (hiso : Nonempty (G₀ ≃g (⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)))
    (hspex : G₀.IsSpexExtremal H) :
    ¬ H.IsMinor G₀ ∧ G₀.IsMinorSpexExtremal H ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = Fintype.card V₀ → G.IsMinorSpexExtremal H → G.IsSpexExtremal H := by
  obtain ⟨e₀⟩ := hiso
  have hn_minor : ¬ H.IsMinor G₀ := fun hm ↦
    ((free_congr_right e₀).mp hspex.free)
      (isContained_of_isMinor_join_disjointCliquesGraph (e₀.isMinor_congr_right.mp hm))
  have hm_spex₀ : G₀.IsMinorSpexExtremal H := hspex.isMinorSpexExtremal hn_minor
  refine ⟨hn_minor, hm_spex₀, fun {V} _ G _ hcard hG ↦ ?_⟩
  classical
  let eqV : V₀ ≃ V := Fintype.equivOfCardEq hcard.symm
  let G₁ : SimpleGraph V := G₀.map eqV.toEmbedding
  have iso₁ : G₀ ≃g G₁ := Iso.map eqV G₀
  have hG₁_spex : G₁.IsSpexExtremal H := (iso₁.isSpexExtremal_iff H).mp hspex
  have hG₁_mspex : G₁.IsMinorSpexExtremal H := (iso₁.isMinorSpexExtremal_iff H).mp hm_spex₀
  have hle : G₁.adjSpectralRadius ≤ G.adjSpectralRadius :=
    hG.adjSpectralRadius_le hG₁_mspex.not_isMinor
  exact ⟨free_of_not_isMinor hG.not_isMinor,
    fun G' _ hG' ↦ (hG₁_spex.adjSpectralRadius_le hG').trans hle⟩

/-- When `G₀` is isomorphic to `(⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)` and is
the unique `H`-extremal graph of order `Fintype.card V₀` up to isomorphism, `G₀` is also the
unique `H`-minor-extremal graph of order `Fintype.card V₀` up to isomorphism, and
`G.IsMinorSpexExtremal H ↔ G.IsSpexExtremal H` for every graph `G` of order `Fintype.card V₀`. -/
theorem isMinorSpexExtremal_iff_isSpexExtremal_of_iso_join_disjointCliques {V₀ W : Type*}
    [Fintype V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {H : SimpleGraph W}
    {a s : ℕ} {b : Fin s → ℕ}
    (hiso : Nonempty (G₀ ≃g (⊤ : SimpleGraph (Fin a)).join (disjointCliquesGraph b)))
    (hspex : G₀.IsSpexExtremal H)
    (huniq : ∀ (G' : SimpleGraph V₀) [DecidableRel G'.Adj],
      G'.IsSpexExtremal H → Nonempty (G' ≃g G₀)) :
    ¬ H.IsMinor G₀ ∧ G₀.IsMinorSpexExtremal H ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = Fintype.card V₀ →
      (G.IsMinorSpexExtremal H ↔ G.IsSpexExtremal H) ∧
      (G.IsMinorSpexExtremal H ↔ Nonempty (G ≃g G₀)) := by
  obtain ⟨hn_minor, hm_spex₀, himp⟩ :=
    isMinorSpexExtremal_of_iso_join_disjointCliques hiso hspex
  refine ⟨hn_minor, hm_spex₀, fun {V} _ G _ hcard ↦ ?_⟩
  classical
  have hspex_to_iso : G.IsSpexExtremal H → Nonempty (G ≃g G₀) := fun hG ↦ by
    let eqV : V ≃ V₀ := Fintype.equivOfCardEq hcard
    let G' : SimpleGraph V₀ := G.map eqV.toEmbedding
    have isoG : G ≃g G' := Iso.map eqV G
    obtain ⟨iso'⟩ := huniq G' ((isoG.isSpexExtremal_iff H).mp hG)
    exact ⟨isoG.trans iso'⟩
  have hiso_to_mspex : Nonempty (G ≃g G₀) → G.IsMinorSpexExtremal H := fun ⟨e⟩ ↦
    (e.isMinorSpexExtremal_iff H).mpr hm_spex₀
  exact ⟨⟨himp G hcard, fun hG ↦ hiso_to_mspex (hspex_to_iso hG)⟩,
    ⟨fun hG ↦ hspex_to_iso (himp G hcard hG), hiso_to_mspex⟩⟩

end CliqueJoinMinors

end Papers.arxiv_2303_15635
