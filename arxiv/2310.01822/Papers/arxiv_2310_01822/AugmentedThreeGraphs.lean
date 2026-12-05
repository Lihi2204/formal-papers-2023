module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.WeightedHypergraphTuran
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper `3`-Graphs and Turán Theorems for Augmented `3`-Graphs

Formalization of complete-shadow properness and the general augmented `3`-graph Turán theorems for
Conlon, Piga, and Schülke's *Simplicial Turán problems* (`arXiv:2310.01822`), under standard Lean
axioms.

## Main declarations

- `HasCompleteShadow`, `kns_ratio_three`, `extremalNumber_three_mono_left`,
  `extremalNumber_three_mono_of_card_le`, `extremalNumber_three_mono_of_no_isolated`,
  `extremalNumber_three_mono_of_hasCompleteShadow`, `isProper3Graph_of_hasCompleteShadow`:
  complete-shadow properness criterion and Katona–Nemetz–Simonovits ratio helpers.
- `proof_step_line1228_false`: refutation of the two candidate termwise rational inequalities in
  Section 4 (`main.tex:1228–1235`).
- `peeling_bound`, `theorem_augmentedThreeGraph_of_card_le_one`,
  `theorem_augmentedThreeGraph_general`, `theorem_augmentedThreeGraph`: general and `2`-dimensional
  augmented `3`-graph Turán theorems proved via subcomplex vertex peeling and properness
  telescoping.

## Source correspondence

`main.tex`: Section 1 & Section 4.

## Formalization Notes

- Section 4 (`main.tex:1228–1235` in `arXiv:2310.01822`): both intermediate termwise rational
  inequalities stated to verify the inductive degree hypothesis at `n - 1` reverse strictly for all
  `n ≥ 4` (`proof_step_line1228_false`); Theorem 4.1 itself
  holds and is proved directly via `peeling_bound` and properness telescoping. See
  `README.md#formalization-notes`.
-/

public section

open Finset Filter
open TauCeti (UniformHypergraph)
open scoped Topology

namespace Papers.arxiv_2310_01822

/-! ### 1. Complete-Shadow Properness and KNS Ratio Helpers -/

/-- A `3`-uniform hypergraph `F` has a complete shadow if every pair of distinct vertices lies in
some edge of `F`. -/
def HasCompleteShadow {W : Type*} (F : UniformHypergraph 3 W) : Prop :=
  ∀ x y : W, x ≠ y → ∃ e ∈ F.edges, x ∈ e ∧ y ∈ e

/-- Definitional unfolding of `HasCompleteShadow`. -/
lemma hasCompleteShadow_def {W : Type*} (F : UniformHypergraph 3 W) :
    HasCompleteShadow F = ∀ x y : W, x ≠ y → ∃ e ∈ F.edges, x ∈ e ∧ y ∈ e := propext Iff.rfl

/-- Characterization of `HasCompleteShadow`. -/
@[simp, grind =] lemma hasCompleteShadow_iff {W : Type*} (F : UniformHypergraph 3 W) :
    HasCompleteShadow F ↔ ∀ x y : W, x ≠ y → ∃ e ∈ F.edges, x ∈ e ∧ y ∈ e := Iff.rfl

/-- Katona–Nemetz–Simonovits averaging ratio for `3`-uniform hypergraphs: for `4 ≤ n`,
`(n - 3) * ex^{(3)}(n, F) ≤ n * ex^{(3)}(n - 1, F)`. -/
theorem kns_ratio_three {W : Type*} (F : UniformHypergraph 3 W) {n : ℕ} (hn : 4 ≤ n) :
    (n - 3) * UniformHypergraph.extremalNumber 3 n F ≤
      n * UniformHypergraph.extremalNumber 3 (n - 1) F := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  have hstep := UniformHypergraph.extremalNumber_div_choose_antitone_step (F := F) hm
  have hch_m : (0 : ℝ) < (m.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hch_s : (0 : ℝ) < ((m + 1).choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmul_real : ((m + 1 - 3 : ℕ) : ℝ) * ((m + 1).choose 3 : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose 3 : ℝ) := by
    have h := Nat.choose_mul_succ_eq m 3
    exact_mod_cast (by linarith : (m + 1 - 3) * (m + 1).choose 3 = (m + 1) * m.choose 3)
  have hcross := (div_le_div_iff₀ hch_s hch_m).mp hstep
  have hscaled : ((m + 1 - 3 : ℕ) : ℝ) *
      (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) * (m.choose 3 : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (UniformHypergraph.extremalNumber 3 m F : ℝ) * (m.choose 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg (m + 1 - 3))
    nlinarith only [h1, hmul_real]
  simpa [Nat.add_sub_cancel] using
    (Nat.cast_le (α := ℝ)).mp (by exact_mod_cast le_of_mul_le_mul_right hscaled hch_m)

private lemma extremalNumber_three_eq_zero_of_all_embeds {W : Type*}
    {F : UniformHypergraph 3 W} {k : ℕ}
    (hall : ∀ H : UniformHypergraph 3 (Fin k), F.Embeds H) :
    UniformHypergraph.extremalNumber 3 k F = 0 := by
  have hemp : {m : ℕ | ∃ H : UniformHypergraph 3 (Fin k), ¬ F.Embeds H ∧ #H.edges = m} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun H hH _ ↦ hH (hall H)
  rw [UniformHypergraph.extremalNumber_def, hemp, csSup_empty, Nat.bot_eq_zero]

private def liftEdgeGraph {m n : ℕ} (hmn : m ≤ n) (H : UniformHypergraph 3 (Fin m)) :
    UniformHypergraph 3 (Fin n) where
  edges := H.edges.image (Finset.map (Fin.castLEEmb hmn))
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [Finset.card_map, H.edge_card e₀ he₀]

private lemma extremalNumber_three_mono_aux {W : Type*} (F : UniformHypergraph 3 W)
    {m n : ℕ} (hmn : m ≤ n) (hlift : ∀ H : UniformHypergraph 3 (Fin m), ¬ F.Embeds H →
      ¬ F.Embeds (liftEdgeGraph hmn H)) :
    UniformHypergraph.extremalNumber 3 m F ≤ UniformHypergraph.extremalNumber 3 n F := by
  by_cases hne : ∃ H : UniformHypergraph 3 (Fin m), ¬ F.Embeds H
  · obtain ⟨H, hHfree, hHcard⟩ :=
      UniformHypergraph.exists_not_embeds_card_edges_eq_extremalNumber hne
    have hcard_H' : #(liftEdgeGraph hmn H).edges = #H.edges :=
      Finset.card_image_of_injective _ (Finset.mapEmbedding (Fin.castLEEmb hmn)).injective
    have hex := UniformHypergraph.card_edges_le_extremalNumber (hlift H hHfree)
    rwa [Fintype.card_fin, hcard_H', hHcard] at hex
  · rw [extremalNumber_three_eq_zero_of_all_embeds fun H ↦ by by_contra h; exact hne ⟨H, h⟩]
    exact Nat.zero_le _

private lemma pull_castLE_hom {W : Type*} {F : UniformHypergraph 3 W} {m n : ℕ} {hmn : m ≤ n}
    {H : UniformHypergraph 3 (Fin m)} {f : W → Fin n} (hfhom : F.IsHom (liftEdgeGraph hmn H) f)
    {g : W → Fin m} (hg : ∀ w : W, (f w).val < m → (g w).val = (f w).val) :
    F.IsHom H g := UniformHypergraph.isHom_iff.mpr fun e he ↦ by
  rcases Finset.mem_image.mp (hfhom.image_mem he) with ⟨e₀, he₀, he₀_eq⟩
  have he_eq : e.image g = e₀ := by
    ext y; simp only [Finset.mem_image]; constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Finset.mem_map.mp (he₀_eq ▸ Finset.mem_image_of_mem f hw) with ⟨z, hz, hz_eq⟩
      have hval := congrArg (Fin.val : Fin n → ℕ) hz_eq; dsimp [Fin.castLEEmb] at hval
      rwa [show g w = z from Fin.ext ((hg w (hval ▸ z.isLt)).trans hval.symm)]
    · intro hy
      rcases Finset.mem_image.mp (he₀_eq ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩) with ⟨w, hw, hfw⟩
      have hval := congrArg (Fin.val : Fin n → ℕ) hfw; dsimp [Fin.castLEEmb] at hval
      exact ⟨w, hw, Fin.ext ((hg w (hval ▸ y.isLt)).trans hval)⟩
  rwa [he_eq]

/-- Left-monotonicity of `extremalNumber 3 n F` along `3`-graph embeddings `F.Embeds F'`. -/
theorem extremalNumber_three_mono_left {U W : Type*} [DecidableEq W]
    {F : UniformHypergraph 3 U} {F' : UniformHypergraph 3 W} (hFE : F.Embeds F') (n : ℕ) :
    UniformHypergraph.extremalNumber 3 n F ≤ UniformHypergraph.extremalNumber 3 n F' := by
  rw [UniformHypergraph.extremalNumber_def, UniformHypergraph.extremalNumber_def]
  rcases UniformHypergraph.embeds_iff.mp hFE with ⟨g, hg⟩
  have hsub : {m : ℕ | ∃ H : UniformHypergraph 3 (Fin n), ¬ F.Embeds H ∧ #H.edges = m} ⊆
      {m : ℕ | ∃ H : UniformHypergraph 3 (Fin n), ¬ F'.Embeds H ∧ #H.edges = m} := by
    rintro m ⟨H, hHfree, rfl⟩
    exact ⟨H, fun hemb ↦ let ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hemb
      hHfree (UniformHypergraph.embeds_iff.mpr ⟨f ∘ g, hf.comp hg⟩), rfl⟩
  by_cases hne :
      {m : ℕ | ∃ H : UniformHypergraph 3 (Fin n), ¬ F.Embeds H ∧ #H.edges = m}.Nonempty
  · exact csSup_le_csSup (UniformHypergraph.bddAbove_extremalNumber_set 3 n F') hne hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero]; exact Nat.zero_le _

/-- Monotonicity of `extremalNumber 3 m F` in `m` whenever `Fintype.card W ≤ m`. -/
theorem extremalNumber_three_mono_of_card_le {W : Type*} [Fintype W]
    (F : UniformHypergraph 3 W) {m n : ℕ} (hmW : Fintype.card W ≤ m) (hmn : m ≤ n) :
    UniformHypergraph.extremalNumber 3 m F ≤ UniformHypergraph.extremalNumber 3 n F := by
  classical
  refine extremalNumber_three_mono_aux F hmn fun H hHfree hemb ↦ ?_
  obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hemb
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Finset W := Finset.univ.filter fun w : W ↦ (f w).val < m
  let embS : S ↪ Fin m :=
    { toFun := fun w ↦ ⟨(f w.1).val, (Finset.mem_filter.mp w.2).2⟩
      inj' := fun a b hab ↦ Subtype.ext (hfinj (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab))) }
  let imgS : Finset (Fin m) := Finset.univ.map embS
  have hcard_compl : Fintype.card (↥(Finset.univ \ S)) ≤ Fintype.card (↥(Finset.univ \ imgS)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, show #imgS = #S from (Finset.card_map embS).trans (by simp)]
    have := Finset.card_le_univ S; omega
  let ψ := ((Fintype.equivFin (↥(Finset.univ \ S))).toEmbedding.trans
    (Fin.castLEEmb hcard_compl)).trans (Fintype.equivFin (↥(Finset.univ \ imgS))).symm.toEmbedding
  let g : W → Fin m := fun w ↦ if hw : (f w).val < m then ⟨(f w).val, hw⟩ else
    (ψ ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h ↦ hw (Finset.mem_filter.mp h).2⟩⟩).1
  have hginj : Function.Injective g := fun w₁ w₂ hEq ↦ by
    dsimp only [g] at hEq; split_ifs at hEq with h1 h2 h2
    · exact hfinj (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hEq))
    · exact absurd (Finset.mem_map.mpr ⟨⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩,
        Finset.mem_univ _, hEq⟩) (Finset.mem_sdiff.mp (ψ ⟨w₂, _⟩).2).2
    · exact absurd (Finset.mem_map.mpr ⟨⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩,
        Finset.mem_univ _, hEq.symm⟩) (Finset.mem_sdiff.mp (ψ ⟨w₁, _⟩).2).2
    · exact congrArg Subtype.val (ψ.injective (Subtype.ext hEq))
  exact hHfree (UniformHypergraph.embeds_iff.mpr ⟨g, UniformHypergraph.isEmbed_iff.mpr
    ⟨hginj, pull_castLE_hom hfhom fun w hw ↦ by dsimp only [g]; split_ifs; rfl⟩⟩)

/-- Monotonicity of `extremalNumber 3 m F` in `m` whenever `F` has no isolated vertices. -/
theorem extremalNumber_three_mono_of_no_isolated {W : Type*}
    (F : UniformHypergraph 3 W) (hno : ∀ w : W, ∃ e ∈ F.edges, w ∈ e) {m n : ℕ} (hmn : m ≤ n) :
    UniformHypergraph.extremalNumber 3 m F ≤ UniformHypergraph.extremalNumber 3 n F := by
  classical
  refine extremalNumber_three_mono_aux F hmn fun H hHfree hemb ↦ ?_
  obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hemb
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hlt : ∀ w : W, (f w).val < m := fun w ↦ by
    obtain ⟨e, he, hw⟩ := hno w
    rcases Finset.mem_image.mp (hfhom.image_mem he) with ⟨e₀, _, he₀_eq⟩
    rcases Finset.mem_map.mp (he₀_eq ▸ Finset.mem_image_of_mem f hw) with ⟨z, _, hz⟩
    have := congrArg Fin.val hz; dsimp [Fin.castLEEmb] at this; omega
  let g : W → Fin m := fun w ↦ ⟨(f w).val, hlt w⟩
  exact hHfree (UniformHypergraph.embeds_iff.mpr ⟨g, UniformHypergraph.isEmbed_iff.mpr
    ⟨fun _ _ h ↦ hfinj (Fin.ext (by simpa [g] using congrArg Fin.val h)),
      pull_castLE_hom hfhom fun _ _ ↦ rfl⟩⟩)

/-- Monotonicity of `extremalNumber 3 m F` under `HasCompleteShadow F` and `2 ≤ Fintype.card W`.
-/
theorem extremalNumber_three_mono_of_hasCompleteShadow {W : Type*} [Fintype W]
    (F : UniformHypergraph 3 W) (hW : 2 ≤ Fintype.card W) (hF : HasCompleteShadow F)
    {m n : ℕ} (hmn : m ≤ n) :
    UniformHypergraph.extremalNumber 3 m F ≤ UniformHypergraph.extremalNumber 3 n F := by
  refine extremalNumber_three_mono_of_no_isolated F (fun w ↦ ?_) hmn
  obtain ⟨y, _, hyw⟩ := Finset.exists_mem_ne (by rw [Finset.card_univ]; exact hW) w
  obtain ⟨e, he, hw, _⟩ := hF w y hyw.symm; exact ⟨e, he, hw⟩

/-- Every `3`-uniform hypergraph with a complete shadow is proper. -/
theorem isProper3Graph_of_hasCompleteShadow {W : Type*}
    (F : UniformHypergraph 3 W) (hF : HasCompleteShadow F) : IsProper3Graph F := by
  classical
  intro ε hε
  by_cases hsub : Subsingleton W
  · refine ⟨2, by decide, fun n hn ↦ ?_⟩
    have hFemp : F.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hc := F.edge_card e he
      rcases e.eq_empty_or_nonempty with rfl | ⟨x, _⟩
      · simp at hc
      · have hle : #e ≤ 1 := (Finset.card_le_card fun y _ ↦
          Finset.mem_singleton.mpr (Subsingleton.elim y x)).trans_eq (Finset.card_singleton x)
        omega
    have hz : ∀ k ≥ 1, UniformHypergraph.extremalNumber 3 k F = 0 := fun k hk ↦
      extremalNumber_three_eq_zero_of_all_embeds fun H ↦ UniformHypergraph.embeds_iff.mpr
        ⟨fun _ ↦ ⟨0, by omega⟩, UniformHypergraph.isEmbed_iff.mpr
          ⟨fun a b _ ↦ Subsingleton.elim a b, UniformHypergraph.isHom_iff.mpr fun e he ↦
            absurd (hFemp ▸ he) (Finset.notMem_empty _)⟩⟩
    rw [hz n (by omega), hz (n - 1) (by omega)]; simp
  · rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨x₀, y₀, hxy₀⟩ := ‹Nontrivial W›
    have hFne : F.edges.Nonempty := let ⟨e, he, _, _⟩ := hF x₀ y₀ hxy₀; ⟨e, he⟩
    refine ⟨4, by decide, fun n hn ↦ ?_⟩; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm3 : 3 ≤ m := by omega
    obtain ⟨G, hGfree, hGcard⟩ := UniformHypergraph.exists_not_embeds_card_edges_eq_extremalNumber
      (n := m) ⟨UniformHypergraph.empty 3 (Fin m),
        UniformHypergraph.not_embeds_empty_of_edges_nonempty hFne⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin m, 3 * #G.edges ≤ m * G.degree v := by
      by_contra! hlt
      have := (Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun v _ ↦ hlt v).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul])
      rw [← Finset.mul_sum, G.sum_degree_eq_mul_card_edges] at this; omega
    let π : Fin (m + 1) → Fin m := fun i ↦ if hi : i.val < m then ⟨i.val, hi⟩ else v
    have hπ_cs : ∀ x : Fin m, π x.castSucc = x := fun x ↦ by simp [π, x.isLt]
    have hπ_last : π (Fin.last m) = v := by simp [π]
    let Gdup : UniformHypergraph 3 (Fin (m + 1)) :=
      { edges := (Finset.univ.powersetCard 3).filter fun e ↦ e.image π ∈ G.edges
        edge_card := fun e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
    have hGdup_free : ¬ F.Embeds Gdup := by
      rw [UniformHypergraph.embeds_iff]; rintro ⟨f, hf⟩
      rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨_, hfhom⟩
      have hπf_inj : Function.Injective (π ∘ f) := fun x y hxy ↦ by
        by_contra hne; obtain ⟨e, heF, hxe, hye⟩ := hF x y hne
        have he_G : (e.image (π ∘ f)) ∈ G.edges := by
          rw [← Finset.image_image]; exact (Finset.mem_filter.mp (hfhom.image_mem heF)).2
        exact hne ((Finset.card_image_iff (f := π ∘ f) (s := e)).mp
          ((G.edge_card _ he_G).trans (F.edge_card e heF).symm) hxe hye hxy)
      exact hGfree (UniformHypergraph.embeds_iff.mpr ⟨π ∘ f, UniformHypergraph.isEmbed_iff.mpr
        ⟨hπf_inj, UniformHypergraph.isHom_iff.mpr fun e he ↦ by
          rw [← Finset.image_image]; exact (Finset.mem_filter.mp (hfhom.image_mem he)).2⟩⟩)
    let liftEdge : Finset (Fin m) → Finset (Fin (m + 1)) := Finset.map Fin.castSuccEmb
    let dupEdge : Finset (Fin m) → Finset (Fin (m + 1)) :=
      fun e ↦ insert (Fin.last m) ((e.erase v).map Fin.castSuccEmb)
    have hdup_img : ∀ {e : Finset (Fin m)}, v ∈ e → (dupEdge e).image π = e := fun {e} hve ↦ by
      ext x; simp only [dupEdge, Finset.image_insert, Finset.mem_insert, Finset.mem_image,
        Finset.mem_map, Fin.coe_castSuccEmb, hπ_last]
      exact ⟨fun h ↦ h.elim (· ▸ hve) fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦
          by rw [← hEq, hπ_cs a]; exact Finset.mem_of_mem_erase ha,
        fun hxe ↦ if hxv : x = v then Or.inl hxv else
          Or.inr ⟨x.castSucc, ⟨x, Finset.mem_erase.mpr ⟨hxv, hxe⟩, rfl⟩, hπ_cs x⟩⟩
    have hcard_dup : #G.edges + G.degree v ≤ #Gdup.edges := by
      have hS1 : G.edges.image liftEdge ⊆ Gdup.edges := fun s hs ↦ by
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        have him : (liftEdge e).image π = e := by
          ext x; simp only [liftEdge, Finset.mem_image, Finset.mem_map, Fin.coe_castSuccEmb]
          exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by rw [← h, hπ_cs a]; exact ha,
            fun hx ↦ ⟨x.castSucc, ⟨x, hx, rfl⟩, hπ_cs x⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by simp [liftEdge, G.edge_card e he]⟩, by rwa [him]⟩
      have hS2 : (G.incEdges v).image dupEdge ⊆ Gdup.edges := fun s hs ↦ by
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rcases G.mem_incEdges_iff.mp he with ⟨heG, hve⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          dsimp only [dupEdge]
          rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
            Finset.card_erase_of_mem hve, G.edge_card e heG]⟩, (hdup_img hve).symm ▸ heG⟩
      have hdisj : Disjoint (G.edges.image liftEdge) ((G.incEdges v).image dupEdge) :=
        Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
          rcases Finset.mem_image.mp hs1 with ⟨e₁, _, rfl⟩
          rcases Finset.mem_image.mp hs2 with ⟨e₂, _, heq⟩
          rcases Finset.mem_map.mp (heq.symm ▸ Finset.mem_insert_self _ _ :
            Fin.last m ∈ liftEdge e₁) with ⟨a, _, ha⟩
          exact Fin.castSucc_ne_last a ha
      have hinj1 : #(G.edges.image liftEdge) = #G.edges :=
        Finset.card_image_of_injOn fun _ _ _ _ h ↦ (Finset.mapEmbedding Fin.castSuccEmb).injective h
      have hinj2 : #((G.incEdges v).image dupEdge) = #(G.incEdges v) :=
        Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ by
          rw [← hdup_img (G.mem_incEdges_iff.mp he₁).2, ← hdup_img (G.mem_incEdges_iff.mp he₂).2, h]
      rw [UniformHypergraph.degree_def, ← hinj1, ← hinj2, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hS1 hS2)
    have hex_ge : UniformHypergraph.extremalNumber 3 m F + G.degree v ≤
        UniformHypergraph.extremalNumber 3 (m + 1) F := by
      have hex := UniformHypergraph.card_edges_le_extremalNumber hGdup_free
      rw [Fintype.card_fin] at hex; omega
    have hkns := kns_ratio_three F (n := m + 1) (by omega); rw [Nat.add_sub_cancel] at hkns
    have hnat_mul : m * UniformHypergraph.extremalNumber 3 (m + 1) F ≤
        (m + 1) * (m * G.degree v) :=
      (Nat.mul_le_mul_right _ (by omega : m ≤ 3 * (m - 2))).trans
        ((by rw [mul_assoc, show m + 1 - 3 = m - 2 by omega] :
            3 * (m - 2) * UniformHypergraph.extremalNumber 3 (m + 1) F =
              3 * ((m + 1 - 3) * UniformHypergraph.extremalNumber 3 (m + 1) F)).symm ▸
          (Nat.mul_le_mul_left 3 hkns).trans
            ((by ring : 3 * ((m + 1) * UniformHypergraph.extremalNumber 3 m F) =
                (m + 1) * (3 * UniformHypergraph.extremalNumber 3 m F)).symm ▸
              Nat.mul_le_mul_left _ (hGcard ▸ hv)))
    have hex_le_deg : UniformHypergraph.extremalNumber 3 (m + 1) F ≤ (m + 1) * G.degree v :=
      Nat.le_of_mul_le_mul_left (hnat_mul.trans_eq (by ring)) (by omega)
    have hsucc_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiff_real : (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) -
          (UniformHypergraph.extremalNumber 3 m F : ℝ) := by
      have h4 : (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) ≤
          (G.degree v : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hex_le_deg.trans_eq (mul_comm _ _))
      have h1 : (G.degree v : ℝ) ≤ (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) -
          (UniformHypergraph.extremalNumber 3 m F : ℝ) := by
        linarith [show (UniformHypergraph.extremalNumber 3 m F : ℝ) + (G.degree v : ℝ) ≤
          (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) by exact_mod_cast hex_ge]
      linarith [(div_le_iff₀ hsucc_pos).mpr h4]
    have hdiff_nn : 0 ≤ (UniformHypergraph.extremalNumber 3 (m + 1) F : ℝ) -
        (UniformHypergraph.extremalNumber 3 m F : ℝ) :=
      (div_nonneg (Nat.cast_nonneg _) hsucc_pos.le).trans hdiff_real
    simpa [Nat.add_sub_cancel] using hdiff_real.trans (le_mul_of_one_le_left hdiff_nn (by linarith))

/-! ### 2. Proof-Step Counterexample Lemma -/

private lemma one_add_mul_le_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hx) hx]

/-- For every `n ≥ 4`, both candidate termwise rational inequalities comparing step `n - 1` and
step `n` in the degree condition fail strictly. -/
theorem proof_step_line1228_false (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℝ) - 1) ^ (n - 3) * ((n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) + 2) ^ (n - 1)) <
        ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) ^ (n - 2) / ((n : ℝ) + 3) ^ n) ∧
      ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) + 3) ^ n / (((n : ℝ) + 2) ^ (n - 1) * (n : ℝ) ^ n) <
        (n : ℝ) / ((n : ℝ) - 1) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnp3_pos : (0 : ℝ) < (n : ℝ) + 3 := by linarith
  have hq_pos : (0 : ℝ) < ((n : ℝ) - 1) * ((n : ℝ) + 3) := mul_pos hnm1_pos hnp3_pos
  have hstep : ((n : ℝ) * ((n : ℝ) + 2)) / (((n : ℝ) - 1) * ((n : ℝ) + 3)) =
      1 + 3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)) := by field_simp [hq_pos.ne']; ring
  have hbern : ∀ k : ℕ, (1 + (k : ℝ) * (3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)))) *
      (((n : ℝ) - 1) * ((n : ℝ) + 3)) ^ k ≤ ((n : ℝ) * ((n : ℝ) + 2)) ^ k := fun k ↦ by
    have hb := one_add_mul_le_pow_of_nonneg (x := 3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)))
      (by positivity) k
    rw [← hstep, div_pow] at hb; exact (le_div_iff₀ (pow_pos hq_pos k)).mp hb
  constructor
  · have hb_cross := hbern (n - 2)
    rw [show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by push_cast [show 2 ≤ n by omega]; rfl] at hb_cross
    have hpoly : ((n : ℝ) - 3) * ((n : ℝ) + 3) ^ 2 <
        (1 + ((n : ℝ) - 2) * (3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)))) *
          ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
      have hdiff : 0 < 2 * (n : ℝ) ^ 4 + 7 * (n : ℝ) ^ 3 + 36 * (n : ℝ) ^ 2 +
          27 * (n : ℝ) - 81 := by nlinarith [show (16 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
      have heq : (1 + ((n : ℝ) - 2) * (3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)))) *
          ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) - ((n : ℝ) - 3) * ((n : ℝ) + 3) ^ 2 =
          (2 * (n : ℝ) ^ 4 + 7 * (n : ℝ) ^ 3 + 36 * (n : ℝ) ^ 2 + 27 * (n : ℝ) - 81) /
            (((n : ℝ) - 1) * ((n : ℝ) + 3)) := by field_simp [hq_pos.ne']; ring
      linarith [div_pos hdiff hq_pos]
    have hcross_lt : ((n : ℝ) - 1) ^ (n - 3) * ((n : ℝ) - 3) * (((n : ℝ) - 1) * ((n : ℝ) + 3) ^ n) <
        ((n : ℝ) * (n : ℝ) ^ (n - 2)) * ((n : ℝ) * ((n : ℝ) + 2) ^ (n - 1)) := by
      rw [show ((n : ℝ) - 1) ^ (n - 3) * ((n : ℝ) - 3) * (((n : ℝ) - 1) * ((n : ℝ) + 3) ^ n) =
          (((n : ℝ) - 1) * ((n : ℝ) + 3)) ^ (n - 2) * (((n : ℝ) - 3) * ((n : ℝ) + 3) ^ 2) by
          rw [mul_pow, show ((n : ℝ) - 1) ^ (n - 2) = ((n : ℝ) - 1) ^ (n - 3) * ((n : ℝ) - 1) by
            rw [← pow_succ, show n - 3 + 1 = n - 2 by omega],
            show ((n : ℝ) + 3) ^ n = ((n : ℝ) + 3) ^ (n - 2) * ((n : ℝ) + 3) ^ 2 by
            rw [← pow_add, show n - 2 + 2 = n by omega]]; ring,
        show ((n : ℝ) * (n : ℝ) ^ (n - 2)) * ((n : ℝ) * ((n : ℝ) + 2) ^ (n - 1)) =
          ((n : ℝ) * ((n : ℝ) + 2)) ^ (n - 2) * ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) by
          rw [mul_pow, show ((n : ℝ) + 2) ^ (n - 1) = ((n : ℝ) + 2) ^ (n - 2) * ((n : ℝ) + 2) by
            rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]; ring]
      exact (mul_lt_mul_of_pos_left hpoly (by positivity)).trans_le (by
        have h1 := mul_le_mul_of_nonneg_right hb_cross
          (by positivity : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 2))
        nlinarith only [h1])
    rw [div_mul_div_comm]; exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr hcross_lt
  · have hb_cross := hbern (n - 1)
    rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by push_cast [show 1 ≤ n by omega]; rfl] at hb_cross
    have hpoly : ((n : ℝ) - 1) * ((n : ℝ) + 3) <
        (1 + ((n : ℝ) - 1) * (3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)))) * (n : ℝ) ^ 2 := by
      have heq : (1 + ((n : ℝ) - 1) * (3 / (((n : ℝ) - 1) * ((n : ℝ) + 3)))) * (n : ℝ) ^ 2 -
          ((n : ℝ) - 1) * ((n : ℝ) + 3) = ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 9) / ((n : ℝ) + 3) := by
        field_simp [hnm1_pos.ne', hnp3_pos.ne']; ring
      linarith [div_pos (by nlinarith : 0 < (n : ℝ) ^ 2 - 3 * (n : ℝ) + 9) hnp3_pos]
    have hcross_lt : ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) + 3) ^ n * ((n : ℝ) - 1) <
        (n : ℝ) * (((n : ℝ) + 2) ^ (n - 1) * (n : ℝ) ^ n) := by
      rw [show ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) + 3) ^ n * ((n : ℝ) - 1) =
          (((n : ℝ) - 1) * ((n : ℝ) + 3)) ^ (n - 1) * (((n : ℝ) - 1) * ((n : ℝ) + 3)) by
          rw [mul_pow, show ((n : ℝ) + 3) ^ n = ((n : ℝ) + 3) ^ (n - 1) * ((n : ℝ) + 3) by
            rw [← pow_succ, show n - 1 + 1 = n by omega]]; ring,
        show (n : ℝ) * (((n : ℝ) + 2) ^ (n - 1) * (n : ℝ) ^ n) =
          ((n : ℝ) * ((n : ℝ) + 2)) ^ (n - 1) * (n : ℝ) ^ 2 by
          rw [mul_pow, show (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) by
            rw [← pow_succ, show n - 1 + 1 = n by omega]]; ring]
      exact (mul_lt_mul_of_pos_left hpoly (by positivity)).trans_le (by
        have h1 := mul_le_mul_of_nonneg_right hb_cross (by positivity : 0 ≤ (n : ℝ) ^ 2)
        nlinarith only [h1])
    exact (div_lt_div_iff₀ (by positivity) hnm1_pos).mpr hcross_lt

/-! ### 3. Degree Bounds, Subcomplex Peeling, and Analytic Estimates -/

private lemma uniformDegree_induce_pair_le {n : ℕ} (H : SimplicialComplex (Fin n))
    (T : Finset (Fin n)) (i : ℕ) (x y : {z : Fin n // z ∈ T}) :
    (H.induce T).uniformDegree i {x, y} ≤ H.uniformDegree i {x.1, y.1} := by
  rw [SimplicialComplex.uniformDegree_def, SimplicialComplex.uniformDegree_def]
  refine Finset.card_le_card_of_injOn (Finset.map (Function.Embedding.subtype _)) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h)
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heT, hsub, hc⟩
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimplicialComplex.mem_induce_faces_iff.mp heT,
    fun z hz ↦ ?_, by rw [Finset.card_map, hc]⟩)
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact Finset.mem_map.mpr ⟨x, hsub (by simp), rfl⟩
  · rcases Finset.mem_singleton.mp hz' with rfl; exact Finset.mem_map.mpr ⟨y, hsub (by simp), rfl⟩

private lemma maxPairDegree_eq_zero_of_forall_card_lt {n i : ℕ} (hn : 2 ≤ n)
    {H : SimplicialComplex (Fin n)} (hle : ∀ e ∈ H.faces, #e < i) :
    H.maxPairDegree i = 0 := by
  obtain ⟨x, y, _, hEq⟩ := H.exists_pair_uniformDegree_eq_maxPairDegree i (by simpa using hn)
  rw [← hEq]; apply Nat.le_zero.mp
  refine (H.uniformDegree_le_layerCount i {x, y}).trans ?_
  rw [SimplicialComplex.layerCount_def, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro e he hc; exact absurd (hle e he) (by omega)

private lemma edgeCount_induce_erase_le {n : ℕ} (H : SimplicialComplex (Fin n))
    (T : Finset (Fin n)) (u : {x : Fin n // x ∈ T}) :
    (H.induce T).edgeCount ≤
      (H.induce (T.erase u.1)).edgeCount + (H.induce T).vertDegree u + 1 := by
  rw [SimplicialComplex.edgeCount_induce_eq, SimplicialComplex.edgeCount_induce_eq,
    SimplicialComplex.vertDegree_def]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := H.faces.filter (· ⊆ T)) (p := (u.1 ∉ ·))
  have hnot : (H.faces.filter (· ⊆ T)).filter (u.1 ∉ ·) = H.faces.filter (· ⊆ T.erase u.1) := by
    ext e; simp only [Finset.mem_filter, Finset.subset_erase]; tauto
  have hdeg : #((H.faces.filter (· ⊆ T)).filter fun e ↦ u.1 ∈ e ∧ 2 ≤ #e) ≤
      #((H.induce T).faces.filter fun e ↦ u ∈ e ∧ 2 ≤ #e) := by
    refine Finset.card_le_card_of_injOn (Finset.subtype (· ∈ T)) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heT, hue, hc⟩
      rcases Finset.mem_filter.mp heT with ⟨heH, hsub⟩
      have hm := Finset.subtype_map_of_mem fun _ hx ↦ hsub hx
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimplicialComplex.mem_induce_faces_iff.mpr
        (hm.symm ▸ heH), Finset.mem_subtype.mpr hue, ?_⟩)
      have hc' := congrArg Finset.card hm; rw [Finset.card_map] at hc'; omega
    · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1).2
      rw [← Finset.subtype_map_of_mem fun _ hx ↦ h1 hx,
        ← Finset.subtype_map_of_mem fun _ hx ↦ h2 hx, hEq]
  have hsplit : (H.faces.filter (· ⊆ T)).filter (fun e ↦ ¬ u.1 ∉ e) =
      (H.faces.filter (· ⊆ T)).filter (fun e ↦ u.1 ∈ e ∧ 2 ≤ #e) ∪
        (H.faces.filter (· ⊆ T)).filter (· = ({u.1} : Finset (Fin n))) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_union, not_not]
    refine ⟨fun ⟨heT, hue⟩ ↦ ?_, fun h ↦ by rcases h with ⟨heT, hue, _⟩ | ⟨heT, rfl⟩ <;>
      exact ⟨heT, by simp_all⟩⟩
    rcases (by have := Finset.card_pos.mpr ⟨u.1, hue⟩; omega : #e = 1 ∨ 2 ≤ #e) with h1 | h2
    · obtain ⟨_, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inr ⟨heT, by rw [Finset.mem_singleton.mp hue]⟩
    · exact Or.inl ⟨heT, hue, h2⟩
  have hsing : #((H.faces.filter (· ⊆ T)).filter (· = ({u.1} : Finset (Fin n)))) ≤ 1 :=
    (Finset.card_le_card fun e he ↦
      Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2).trans_eq (Finset.card_singleton _)
  have hunion : #((H.faces.filter (· ⊆ T)).filter (fun e ↦ ¬ u.1 ∉ e)) ≤
      #((H.induce T).faces.filter fun e ↦ u ∈ e ∧ 2 ≤ #e) + 1 :=
    hsplit ▸ (Finset.card_union_le _ _).trans (Nat.add_le_add hdeg hsing)
  rw [hnot] at hpart; omega

private lemma vertDegree_le_vertUniformDegree_two_mul {n : ℕ} (H : SimplicialComplex (Fin n))
    (T : Finset (Fin n)) (u : {x : Fin n // x ∈ T}) :
    ((H.induce T).vertDegree u : ℝ) ≤ ((H.induce T).vertUniformDegree 2 u : ℝ) *
      (1 + ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ)) := by
  let H' := H.induce T
  have hm_le : #T ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hdeg_sum := H'.vertDegree_eq_sum u; rw [Fintype.card_coe T] at hdeg_sum
  have hsplit : H'.vertDegree u ≤
      H'.vertUniformDegree 2 u + ∑ i ∈ Finset.Icc 2 n, H'.vertUniformDegree (i + 1) u := by
    rw [hdeg_sum]
    rcases Nat.lt_or_ge #T 2 with hm2 | hm2
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact Nat.zero_le _
    · rw [show Finset.Icc 2 #T = insert 2 (Finset.Icc 3 #T) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      refine Nat.add_le_add_left ((Finset.sum_bij (t := Finset.Icc 2 (#T - 1)) (fun j _ ↦ j - 1)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel (by omega)])).trans_le
        (Finset.sum_le_sum_of_subset fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)) _
  have hterm : ∀ i ∈ Finset.Icc 2 n, (H'.vertUniformDegree (i + 1) u : ℝ) ≤
      (H'.vertUniformDegree 2 u : ℝ) * (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) := fun i hi ↦ by
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    let E := H'.faces.filter fun e ↦ u ∈ e ∧ #e = i + 1
    let N := H'.vertNeighbors u
    have hcount1 : ∑ e ∈ E, #(e.erase u) = i * H'.vertUniformDegree (i + 1) u := by
      have hc : ∀ e ∈ E, #(e.erase u) = i := fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨_, hu, hc⟩; rw [Finset.card_erase_of_mem hu, hc]; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
        SimplicialComplex.vertUniformDegree_def, mul_comm]
    have hcount2 : ∑ e ∈ E, #(e.erase u) = ∑ v ∈ N, H'.uniformDegree (i + 1) {u, v} := by
      have hlhs : ∑ e ∈ E, #(e.erase u) = ∑ e ∈ E, ∑ v ∈ N, (if v ∈ e then 1 else 0) :=
        Finset.sum_congr rfl fun e he ↦ by
          rcases Finset.mem_filter.mp he with ⟨heH, hue, _⟩
          rw [← Finset.card_filter]; congr 1; ext v
          simp only [Finset.mem_erase, Finset.mem_filter, N]
          rw [SimplicialComplex.mem_vertNeighbors_iff]
          exact ⟨fun ⟨hvu, hve⟩ ↦ ⟨⟨hvu, H'.subset_mem (Finset.insert_subset_iff.mpr
            ⟨hue, Finset.singleton_subset_iff.mpr hve⟩) heH⟩, hve⟩,
            fun ⟨⟨hvu, _⟩, hve⟩ ↦ ⟨hvu, hve⟩⟩
      rw [hlhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [SimplicialComplex.uniformDegree_def, ← Finset.card_filter]; congr 1; ext e
      simp only [Finset.mem_filter, E, Finset.insert_subset_iff, Finset.singleton_subset_iff]; tauto
    have hnat_le : i * H'.vertUniformDegree (i + 1) u ≤
        H'.vertUniformDegree 2 u * H.maxPairDegree (i + 1) := by
      rw [← hcount1, hcount2, ← H'.card_vertNeighbors_eq_vertUniformDegree u]
      refine (Finset.sum_le_sum fun v hv ↦ (uniformDegree_induce_pair_le H T (i + 1) u v).trans
        (H.uniformDegree_pair_le_maxPairDegree (i + 1) fun h ↦
          (SimplicialComplex.mem_vertNeighbors_iff.mp hv).1.symm (Subtype.ext h))).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (i : ℝ)), mul_comm _ (i : ℝ)]
    exact_mod_cast hnat_le
  have hcast : (H'.vertDegree u : ℝ) ≤ (H'.vertUniformDegree 2 u : ℝ) +
      ∑ i ∈ Finset.Icc 2 n, (H'.vertUniformDegree (i + 1) u : ℝ) := by exact_mod_cast hsplit
  have hsum_le : ∑ i ∈ Finset.Icc 2 n, (H'.vertUniformDegree (i + 1) u : ℝ) ≤
      (H'.vertUniformDegree 2 u : ℝ) *
        ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ by simpa [mul_div_assoc] using hterm i hi
  linarith

private lemma pigeonhole_augment3Graph_free {W V' : Type*} [Fintype W] [DecidableEq W]
    [Fintype V'] [DecidableEq V'] {F : UniformHypergraph 3 W} {A : Finset W}
    {H' : SimplicialComplex V'} (hA : A.Nonempty) (hfree : ¬ (augment3Graph F A).Embeds H')
    (hF : F.Embeds (H'.layer 3)) :
    ∃ u : V', (H'.vertUniformDegree 2 u : ℝ) ≤
      (((#A : ℝ) - 1) / (#A : ℝ)) * (Fintype.card V' : ℝ) +
        ((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ) := by
  obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hF
  have hfinj : Function.Injective f := (UniformHypergraph.isEmbed_iff.mp hf).1
  let Uout : Finset V' := Finset.univ \ Finset.univ.image f
  have hUout_card : #Uout = Fintype.card V' - Fintype.card W := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  have hcover : Uout ⊆ A.biUnion fun a ↦
      Uout.filter fun v ↦ ({v, f a} : Finset V') ∉ H'.faces := fun v hv ↦ by
    have hnot : ¬ ∀ x ∈ A, ({v, f x} : Finset V') ∈ H'.faces := fun hmem ↦
      hfree ((embeds_augment3Graph_iff F A H').mpr ⟨f, v, hf, fun w hw ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩), hmem⟩)
    push Not at hnot; rcases hnot with ⟨a, haA, ha_not⟩
    exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_filter.mpr ⟨hv, ha_not⟩⟩
  have hsum_ge : Fintype.card V' - Fintype.card W ≤
      ∑ a ∈ A, #(Uout.filter fun v ↦ ({v, f a} : Finset V') ∉ H'.faces) :=
    hUout_card ▸ (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hmax_ex : ∃ a ∈ A, Fintype.card V' - Fintype.card W ≤
      #A * #(Uout.filter fun v ↦ ({v, f a} : Finset V') ∉ H'.faces) := by
    by_contra! hlt
    have := (Finset.sum_lt_sum_of_nonempty hA fun a ha ↦ hlt a ha).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
    rw [← Finset.mul_sum] at this; have := Finset.card_pos.mpr hA; nlinarith
  obtain ⟨a, _, ha_bound⟩ := hmax_ex
  let u := f a; let M := Uout.filter fun v ↦ ({v, u} : Finset V') ∉ H'.faces
  have hdisj : Disjoint (H'.vertNeighbors u) M := Finset.disjoint_left.mpr fun v hvN hvM ↦ by
    have hmem := (SimplicialComplex.mem_vertNeighbors_iff.mp hvN).2
    rw [Finset.pair_comm] at hmem; exact (Finset.mem_filter.mp hvM).2 hmem
  have hcard_sum : H'.vertUniformDegree 2 u + #M ≤ Fintype.card V' - 1 := by
    rw [← H'.card_vertNeighbors_eq_vertUniformDegree u, ← Finset.card_union_of_disjoint hdisj,
      ← show #(Finset.univ.erase u) = Fintype.card V' - 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]]
    exact Finset.card_le_card (Finset.union_subset
      (fun v hv ↦ Finset.mem_erase.mpr ⟨(SimplicialComplex.mem_vertNeighbors_iff.mp hv).1,
        Finset.mem_univ v⟩)
      (fun v hv ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ (Finset.mem_sdiff.mp
        (Finset.mem_filter.mp hv).1).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hEq.symm⟩),
        Finset.mem_univ v⟩))
  have hW_le := Fintype.card_le_of_injective f hfinj
  have hV_pos : 1 ≤ Fintype.card V' := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨u⟩)
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hbound_real : (Fintype.card V' : ℝ) - (Fintype.card W : ℝ) ≤ (#A : ℝ) * (#M : ℝ) := by
    have h1 : ((Fintype.card V' - Fintype.card W : ℕ) : ℝ) ≤ ((#A * #M : ℕ) : ℝ) := by
      exact_mod_cast ha_bound
    push_cast [hW_le] at h1; exact h1
  have hdeg_real : (H'.vertUniformDegree 2 u : ℝ) + (#M : ℝ) ≤ (Fintype.card V' : ℝ) - 1 := by
    have h1 : ((H'.vertUniformDegree 2 u + #M : ℕ) : ℝ) ≤ ((Fintype.card V' - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_sum
    push_cast [hV_pos] at h1; exact h1
  have hM_ge : ((Fintype.card V' : ℝ) - (Fintype.card W : ℝ)) / (#A : ℝ) ≤ (#M : ℝ) :=
    (div_le_iff₀ hApos).mpr (by linarith)
  exact ⟨u, by linarith [show (Fintype.card V' : ℝ) - 1 -
      ((Fintype.card V' : ℝ) - (Fintype.card W : ℝ)) / (#A : ℝ) =
      (((#A : ℝ) - 1) / (#A : ℝ)) * (Fintype.card V' : ℝ) +
        ((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ) by field_simp [hApos.ne']; ring]⟩

private lemma layer_three_embeds_complete4_of_card_ge_four {V : Type*} [DecidableEq V]
    {H : SimplicialComplex V} {e : Finset V} (heH : e ∈ H.faces) (he4 : 4 ≤ #e) :
    (UniformHypergraph.complete 3 (Fin 4)).Embeds (H.layer 3) := by
  obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq he4
  let eqv : Fin 4 ≃ s := (Fintype.equivFinOfCardEq (by simp [hsCard])).symm
  refine UniformHypergraph.embeds_iff.mpr ⟨Subtype.val ∘ eqv,
    UniformHypergraph.isEmbed_iff.mpr ⟨Subtype.val_injective.comp eqv.injective,
      UniformHypergraph.isHom_iff.mpr fun t ht ↦
        SimplicialComplex.mem_layer_edges_iff.mpr ⟨H.subset_mem (fun _ hx ↦
          let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hsSub (eqv i).2) heH,
          by rw [Finset.card_image_of_injective _ (Subtype.val_injective.comp eqv.injective),
            UniformHypergraph.mem_edges_complete.mp ht]⟩⟩⟩

private lemma forall_card_le_three_of_cond {W V' : Type*} [DecidableEq V']
    {F : UniformHypergraph 3 W} {H' : SimplicialComplex V'}
    (hcond : (∀ e ∈ H'.faces, #e ≠ 4) ∨ F.Embeds (UniformHypergraph.complete 3 (Fin 4)))
    (hF_not : ¬ F.Embeds (H'.layer 3)) : ∀ e ∈ H'.faces, #e ≤ 3 := fun e he ↦ by
  by_contra! hge4
  rcases hcond with hno4 | hK4
  · obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #e)
    exact hno4 s (H'.subset_mem hsSub he) hsCard
  · obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hK4
    obtain ⟨g, hg⟩ := UniformHypergraph.embeds_iff.mp
      (layer_three_embeds_complete4_of_card_ge_four he (by omega))
    exact hF_not (UniformHypergraph.embeds_iff.mpr ⟨g ∘ f, hg.comp hf⟩)

private lemma edgeCount_le_of_not_embeds_layer3 {W V' : Type*} [Fintype V'] [DecidableEq V']
    {F : UniformHypergraph 3 W} {H' : SimplicialComplex V'}
    (hm4 : 4 ≤ Fintype.card V' + 1) (hF_not : ¬ F.Embeds (H'.layer 3))
    (hle3 : ∀ e ∈ H'.faces, #e ≤ 3) :
    H'.edgeCount ≤ UniformHypergraph.extremalNumber 3 (Fintype.card V') F +
      (Fintype.card V').choose 2 + Fintype.card V' + 1 := by
  have hsum : H'.edgeCount =
      H'.layerCount 0 + H'.layerCount 1 + H'.layerCount 2 + H'.layerCount 3 := by
    rw [SimplicialComplex.edgeCount_eq_sum_layerCount]
    have h0 : ∀ k ∈ Finset.range (Fintype.card V' + 1) \ {0, 1, 2, 3}, H'.layerCount k = 0 :=
      fun k hk ↦ by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hk
        rw [SimplicialComplex.layerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hc; have := hle3 e he; omega
    have hsub : ({0, 1, 2, 3} : Finset ℕ) ⊆ Finset.range (Fintype.card V' + 1) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp only [Finset.mem_range]; omega
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero h0, zero_add]
    simp [Finset.sum_insert, add_assoc]
  have hc0 := H'.layerCount_zero_le_one
  have hc1 : H'.layerCount 1 ≤ Fintype.card V' := by
    simpa [Nat.choose_one_right] using H'.layerCount_le_choose 1
  have hc2 := H'.layerCount_le_choose 2
  have hc3 : H'.layerCount 3 ≤ UniformHypergraph.extremalNumber 3 (Fintype.card V') F := by
    simpa [SimplicialComplex.card_layer_edges_eq_layerCount] using
      UniformHypergraph.card_edges_le_extremalNumber hF_not
  omega

/-- Subcomplex vertex-peeling upper bound on `(H.induce T).edgeCount` for `(augment3Graph F A)`-free
simplicial complexes `H` with `A.Nonempty`. -/
theorem peeling_bound {W : Type*} [Fintype W] [DecidableEq W]
    {F : UniformHypergraph 3 W} {A : Finset W} (hA : A.Nonempty)
    {n : ℕ} {H : SimplicialComplex (Fin n)} (hfree : ¬ (augment3Graph F A).Embeds H)
    (hcond : (∀ e ∈ H.faces, #e ≠ 4) ∨ F.Embeds (UniformHypergraph.complete 3 (Fin 4)))
    {S : ℝ} (hS : 1 + ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) ≤ S)
    (M₀ : ℕ) (hM₀ : 4 ≤ M₀) :
    ∀ (m : ℕ), M₀ ≤ m → ∀ T : Finset (Fin n), #T = m →
      ∃ m₀ : ℕ, M₀ ≤ m₀ ∧ m₀ ≤ m ∧ ((H.induce T).edgeCount : ℝ) ≤
        (if m₀ = M₀ then (2 : ℝ) ^ M₀ else (UniformHypergraph.extremalNumber 3 m₀ F : ℝ) +
          (m₀.choose 2 : ℝ) + (m₀ : ℝ) + 1) +
        ∑ k ∈ Finset.Ioc m₀ m, (((((#A : ℝ) - 1) / (#A : ℝ)) * (k : ℝ) +
          ((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ)) * S + 1) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM₀ T hTm
    rcases hmM₀.eq_or_lt with rfl | hm_gt
    · refine ⟨M₀, le_rfl, le_rfl, ?_⟩
      simp only [↓reduceIte, Finset.Ioc_self, Finset.sum_empty, add_zero]
      have hle := (H.induce T).edgeCount_le_two_pow; rw [Fintype.card_coe, hTm] at hle
      exact_mod_cast hle
    · by_cases hF_emb : F.Embeds ((H.induce T).layer 3)
      · have hT_free : ¬ (augment3Graph F A).Embeds (H.induce T) := fun h ↦ hfree h.of_induce
        obtain ⟨u, hu_deg2⟩ := pigeonhole_augment3Graph_free hA hT_free hF_emb
        rw [Fintype.card_coe, hTm] at hu_deg2
        have hS_nn : 0 ≤ S := by
          have : 0 ≤ ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) :=
            Finset.sum_nonneg fun i _ ↦ by positivity
          linarith
        have hdeg_le : ((H.induce T).vertDegree u : ℝ) ≤
            (((((#A : ℝ) - 1) / (#A : ℝ)) * (m : ℝ) +
              ((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ)) * S) :=
          (vertDegree_le_vertUniformDegree_two_mul H T u).trans
            ((mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hu_deg2 hS_nn))
        obtain ⟨m₀, hm₀M, hm₀m1, hIH⟩ := ih (m - 1) (by omega) (by omega) (T.erase u.1)
          (by rw [Finset.card_erase_of_mem u.2, hTm])
        have hed : ((H.induce T).edgeCount : ℝ) ≤
            ((H.induce (T.erase u.1)).edgeCount : ℝ) + ((H.induce T).vertDegree u : ℝ) + 1 := by
          exact_mod_cast edgeCount_induce_erase_le H T u
        refine ⟨m₀, hm₀M, by omega, ?_⟩
        rw [show Finset.Ioc m₀ m = insert m (Finset.Ioc m₀ (m - 1)) by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
        linarith
      · refine ⟨m, hmM₀, le_rfl, ?_⟩
        rw [ite_eq_right (fun h ↦ absurd h (by omega)), Finset.Ioc_self, Finset.sum_empty, add_zero]
        have hcondT : (∀ e ∈ (H.induce T).faces, #e ≠ 4) ∨
            F.Embeds (UniformHypergraph.complete 3 (Fin 4)) :=
          hcond.elim (fun hno4 ↦ Or.inl fun e he hc4 ↦
            hno4 _ (SimplicialComplex.mem_induce_faces_iff.mp he) (by simpa using hc4)) Or.inr
        have hnat := edgeCount_le_of_not_embeds_layer3 (by rw [Fintype.card_coe, hTm]; omega)
          hF_emb (forall_card_le_three_of_cond hcondT hF_emb)
        rw [Fintype.card_coe, hTm] at hnat; exact_mod_cast hnat

private lemma one_le_exp_three_mul_pow_div {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.exp 3 * (n : ℝ) ^ n / ((n : ℝ) + 3) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (1 + 3 / (n : ℝ)) ^ n ≤ Real.exp 3 := by
    calc (1 + 3 / (n : ℝ)) ^ n ≤ (Real.exp (3 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * (3 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp 3 := by congr 1; field_simp [hn_pos.ne']
  have hdiv : ((n : ℝ) + 3) ^ n / (n : ℝ) ^ n ≤ Real.exp 3 := by
    rw [← div_pow]; simpa [add_div, div_self hn_pos.ne'] using hpow
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ (pow_pos hn_pos n)).mp hdiv])

private lemma tendsto_exp_three_mul_pow_div :
    Tendsto (fun n : ℕ ↦ Real.exp 3 * (n : ℝ) ^ n / ((n : ℝ) + 3) ^ n) atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ ↦ Real.exp (9 / (2 * (n : ℝ) + 3))) atTop (𝓝 1) := by
    simpa [Real.exp_zero] using (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds)).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn
  · exact one_le_exp_three_mul_pow_div hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul : 6 * (n : ℝ) / (2 * (n : ℝ) + 3) ≤ (n : ℝ) * Real.log (1 + 3 / (n : ℝ)) := by
      rw [← show (n : ℝ) * (2 * (3 / (n : ℝ)) / (3 / (n : ℝ) + 2)) =
          6 * (n : ℝ) / (2 * (n : ℝ) + 3) by field_simp [hn_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg (by positivity)) hn_pos.le
    have hexp : Real.exp (6 * (n : ℝ) / (2 * (n : ℝ) + 3)) ≤ (1 + 3 / (n : ℝ)) ^ n := by
      rw [← show Real.exp ((n : ℝ) * Real.log (1 + 3 / (n : ℝ))) = (1 + 3 / (n : ℝ)) ^ n by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]]
      exact Real.exp_le_exp.mpr hmul
    rw [show (1 + 3 / (n : ℝ)) ^ n = ((n : ℝ) + 3) ^ n / (n : ℝ) ^ n by
      rw [← div_pow, add_div, div_self hn_pos.ne'],
      ← show 3 - 9 / (2 * (n : ℝ) + 3) = 6 * (n : ℝ) / (2 * (n : ℝ) + 3) by
        field_simp [show 2 * (n : ℝ) + 3 ≠ 0 by positivity]; ring, Real.exp_sub] at hexp
    exact (div_le_iff₀ (by positivity)).mpr
      (by linarith [(div_le_div_iff₀ (Real.exp_pos _) (pow_pos hn_pos n)).mp hexp])

private lemma sum_Ioc_log_diff (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) =
      Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma extremalNumber_le_exp_of_proper {W : Type*}
    {F : UniformHypergraph 3 W} (hF : IsProper3Graph F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ m₀ n : ℕ, N₁ ≤ m₀ → m₀ ≤ n →
      (UniformHypergraph.extremalNumber 3 m₀ F : ℝ) ≤
        ((m₀ : ℝ) / (n : ℝ) + 1 / (n : ℝ) + δ) * (UniformHypergraph.extremalNumber 3 n F : ℝ) := by
  obtain ⟨N, _, hN⟩ := hF δ hδ
  refine ⟨max N 1, le_max_right _ _, fun m₀ n hm₀ hmn ↦ ?_⟩
  let q : ℝ := 1 / (1 + δ)
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hexp_bound : ∀ k : ℕ, m₀ ≤ k → (UniformHypergraph.extremalNumber 3 m₀ F : ℝ) ≤
      Real.exp (-q * ∑ j ∈ Finset.Ioc m₀ k, (1 : ℝ) / (j : ℝ)) *
        (UniformHypergraph.extremalNumber 3 k F : ℝ) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hprop := hN (k + 1) (by omega); rw [Nat.add_sub_cancel] at hprop
      have hdiff_ge : q * ((UniformHypergraph.extremalNumber 3 (k + 1) F : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (UniformHypergraph.extremalNumber 3 (k + 1) F : ℝ) -
            (UniformHypergraph.extremalNumber 3 k F : ℝ) :=
        (mul_le_mul_of_nonneg_left hprop hq_pos.le).trans_eq
          (by dsimp [q]; field_simp [show (1 + δ) ≠ 0 by linarith])
      have hstep_le : (UniformHypergraph.extremalNumber 3 k F : ℝ) ≤
          (1 - q / ((k + 1 : ℕ) : ℝ)) * (UniformHypergraph.extremalNumber 3 (k + 1) F : ℝ) := by
        linarith [show q * ((UniformHypergraph.extremalNumber 3 (k + 1) F : ℝ) /
            ((k + 1 : ℕ) : ℝ)) = (q / ((k + 1 : ℕ) : ℝ)) *
            (UniformHypergraph.extremalNumber 3 (k + 1) F : ℝ) by ring]
      have hexp_1 : 1 - q / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-q / ((k + 1 : ℕ) : ℝ)) := by
        simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q / ((k + 1 : ℕ) : ℝ))
      refine ih.trans ((mul_le_mul_of_nonneg_left (hstep_le.trans
        (mul_le_mul_of_nonneg_right hexp_1 (Nat.cast_nonneg _))) (Real.exp_pos _).le).trans_eq ?_)
      rw [show Finset.Ioc m₀ (k + 1) = insert (k + 1) (Finset.Ioc m₀ k) by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlog_sum : Real.log ((n : ℝ) + 1) - Real.log ((m₀ : ℝ) + 1) ≤
      ∑ j ∈ Finset.Ioc m₀ n, (1 : ℝ) / (j : ℝ) := by
    rw [← sum_Ioc_log_diff m₀ n hmn]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hj).1; omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_add_one_pos j) hj_pos)
    rw [Real.log_div (Nat.cast_add_one_pos j).ne' hj_pos.ne'] at hlog
    have hid : ((j : ℝ) + 1) / (j : ℝ) - 1 = (1 : ℝ) / (j : ℝ) := by field_simp [hj_pos.ne']; ring
    linarith
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) + 1 := Nat.cast_add_one_pos m₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  let y : ℝ := ((m₀ : ℝ) + 1) / ((n : ℝ) + 1)
  have hy_pos : 0 < y := div_pos hm0_pos hnp1_pos
  have hexp_le_rpow : Real.exp (-q * ∑ j ∈ Finset.Ioc m₀ n, (1 : ℝ) / (j : ℝ)) ≤ y ^ q := by
    have hmul_le : -q * ∑ j ∈ Finset.Ioc m₀ n, (1 : ℝ) / (j : ℝ) ≤ q * Real.log y := by
      dsimp [y]; rw [Real.log_div hm0_pos.ne' hnp1_pos.ne']; nlinarith
    exact (Real.exp_le_exp.mpr hmul_le).trans_eq (by rw [Real.rpow_def_of_pos hy_pos, mul_comm])
  have hrpow_le : y ^ q ≤ q * y + (1 - q) := by
    simpa [Real.one_rpow] using Real.geom_mean_le_arith_mean2_weighted
      (w₁ := q) (w₂ := 1 - q) (p₁ := y) (p₂ := 1) hq_pos.le (by linarith) hy_pos.le zero_le_one
      (by linarith)
  have hy_sub : y ≤ (m₀ : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
    simpa [add_div] using (show y ≤ ((m₀ : ℝ) + 1) / (n : ℝ) by dsimp [y]; gcongr; linarith)
  have h1mq : 1 - q ≤ δ := by
    dsimp [q]
    rw [show 1 - 1 / (1 + δ) = δ / (1 + δ) by field_simp [show (1 + δ) ≠ 0 by linarith]; ring]
    exact div_le_self hδ.le (by linarith)
  have hcoeff : Real.exp (-q * ∑ j ∈ Finset.Ioc m₀ n, (1 : ℝ) / (j : ℝ)) ≤
      (m₀ : ℝ) / (n : ℝ) + 1 / (n : ℝ) + δ := by
    have hqy : q * y ≤ y := mul_le_of_le_one_left hy_pos.le hq_lt.le; linarith
  exact (hexp_bound n hmn).trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))

private lemma sum_Ioc_cast (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (k : ℝ) = ((b : ℝ) * ((b : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1)) / 2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.sum_insert (by simp), ih]
    push_cast; ring

private lemma choose_two_real_eq {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hnat; push_cast [hn] at this; linarith
  linarith

private lemma const_mul_add_lt_eps_choose_two {n : ℕ} (hn4 : 4 ≤ n) {a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) (hlt : 4 * a + 4 * b < ε * (n : ℝ)) :
    a * (n : ℝ) + b < ε * (n.choose 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hch2 := choose_two_real_eq (n := n) (by omega)
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h1 : (n : ℝ) ≤ 4 * ((n.choose 2 : ℝ) / (n : ℝ)) := by
    rw [hch2]; field_simp [hn_pos.ne']; nlinarith
  have h2 : (1 : ℝ) ≤ 4 * ((n.choose 2 : ℝ) / (n : ℝ)) := by linarith
  have hpos : 0 < (n.choose 2 : ℝ) / (n : ℝ) := by linarith
  have hmul := mul_lt_mul_of_pos_right hlt hpos
  rw [show (ε * (n : ℝ)) * ((n.choose 2 : ℝ) / (n : ℝ)) = ε * (n.choose 2 : ℝ) by
    field_simp [hn_pos.ne']] at hmul
  nlinarith

private lemma edgeCount_univ_induce_eq {n : ℕ} (H : SimplicialComplex (Fin n)) :
    (H.induce Finset.univ).edgeCount = H.edgeCount := by
  rw [SimplicialComplex.edgeCount_induce_eq, SimplicialComplex.edgeCount_def]; congr 1; ext e; simp

/-! ### 4. Main Augmented `3`-Graph Theorems -/

/-- Augmented `3`-graph Turán theorem for `#A ≤ 1`: no properness or maximum-pair-degree hypothesis
is required when `A` is empty or a singleton. -/
theorem theorem_augmentedThreeGraph_of_card_le_one {W : Type*} [Finite W] [DecidableEq W]
    (F : UniformHypergraph 3 W) (A : Finset W) (hA : #A ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ H : SimplicialComplex (Fin n),
      (1 + ε) * ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n.choose 2 : ℝ)) ≤
          (H.edgeCount : ℝ) →
      ((∀ e ∈ H.faces, #e ≠ 4) ∨ F.Embeds (UniformHypergraph.complete 3 (Fin 4))) →
      (augment3Graph F A).Embeds H := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let vF := Fintype.card W
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 * ((2 ^ vF + 1 : ℕ) : ℝ) + 4 * (1 + (2 ^ vF : ℝ))) / ε)
  refine ⟨max (vF + 1) (max M 4), by omega, fun n hn H hHcnt hcond ↦ ?_⟩
  by_contra hfree
  have hltM : 4 * ((2 ^ vF + 1 : ℕ) : ℝ) + 4 * (1 + (2 ^ vF : ℝ)) < ε * (n : ℝ) :=
    ((div_lt_iff₀ hε).mp (lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ n)))).trans_eq
      (mul_comm _ _)
  have hbound : (H.edgeCount : ℝ) ≤ (UniformHypergraph.extremalNumber 3 n F : ℝ) +
      (n.choose 2 : ℝ) + ((2 ^ vF + 1 : ℕ) : ℝ) * (n : ℝ) + (1 + (2 ^ vF : ℝ)) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with hA0 | hA1
    · have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA0
      have hF_not : ¬ F.Embeds (H.layer 3) := fun hemb ↦ by
        obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hemb
        obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
          rw [Finset.card_image_of_injective _ (UniformHypergraph.isEmbed_iff.mp hf).1,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin]; omega :
            #(Finset.univ.image f) < #(Finset.univ : Finset (Fin n)))
        exact hfree ((embeds_augment3Graph_iff F A H).mpr ⟨f, a, hf, fun w hw ↦
          ha.2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩),
          fun x hx ↦ absurd (hA_emp ▸ hx) (Finset.notMem_empty _)⟩)
      have hnat := edgeCount_le_of_not_embeds_layer3 (by rw [Fintype.card_fin]; omega) hF_not
        (forall_card_le_three_of_cond hcond hF_not)
      rw [Fintype.card_fin] at hnat
      have hR : (H.edgeCount : ℝ) ≤ (UniformHypergraph.extremalNumber 3 n F : ℝ) +
          (n.choose 2 : ℝ) + (n : ℝ) + 1 := by exact_mod_cast hnat
      have h2v : (1 : ℝ) ≤ ((2 ^ vF + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      nlinarith [show (0 : ℝ) ≤ (2 ^ vF : ℝ) by positivity, show (0 : ℝ) ≤ (n : ℝ) by positivity]
    · obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hA1
      have hpeel : ∀ (m : ℕ), max vF 3 ≤ m → m ≤ n → ∀ T : Finset (Fin n), #T = m →
          (H.induce T).edgeCount ≤ UniformHypergraph.extremalNumber 3 n F + n.choose 2 +
            (2 ^ vF + 1) * m + (1 + 2 ^ vF) := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm_ge hm_le T hTm
          rcases hm_ge.eq_or_lt with rfl | hm_gt
          · have hle := (H.induce T).edgeCount_le_two_pow; rw [Fintype.card_coe, hTm] at hle
            have hpow_le : 2 ^ max vF 3 ≤ (2 ^ vF + 1) * max vF 3 + (1 + 2 ^ vF) := by
              rcases le_total vF 3 with hv3 | hv3 <;>
                [rw [max_eq_right hv3]; rw [max_eq_left hv3]] <;>
                nlinarith [Nat.one_le_pow vF 2 (by decide)]
            omega
          · by_cases hF_emb : F.Embeds ((H.induce T).layer 3)
            · have hT_free : ¬ (augment3Graph F A).Embeds (H.induce T) := fun h ↦ hfree h.of_induce
              obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hF_emb
              let u := f a₀
              have hdeg_le : (H.induce T).vertDegree u ≤ 2 ^ vF := by
                rw [SimplicialComplex.vertDegree_def]
                refine (Finset.card_le_card (t := (Finset.univ.image f).powerset) fun e he ↦
                  Finset.mem_powerset.mpr fun x hxe ↦ ?_).trans (by
                    rw [Finset.card_powerset]
                    exact Nat.pow_le_pow_right (by decide) Finset.card_image_le)
                by_contra hx_not
                refine hT_free ((embeds_augment3Graph_iff F A (H.induce T)).mpr ⟨f, x, hf,
                  fun w hw ↦ hx_not (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩),
                  fun y hy ↦ (Finset.mem_singleton.mp (ha₀ ▸ hy) ▸ (H.induce T).subset_mem
                    (Finset.insert_subset_iff.mpr ⟨hxe, Finset.singleton_subset_iff.mpr
                      (Finset.mem_filter.mp he).2.1⟩) (Finset.mem_filter.mp he).1)⟩)
              have hed := edgeCount_induce_erase_le H T u
              have hIH := ih (m - 1) (by omega) (by omega) (by omega) (T.erase u.1)
                (by rw [Finset.card_erase_of_mem u.2, hTm])
              have hmul_eq : (2 ^ vF + 1) * (m - 1) + (2 ^ vF + 1) = (2 ^ vF + 1) * m := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
              omega
            · have hcondT : (∀ e ∈ (H.induce T).faces, #e ≠ 4) ∨
                  F.Embeds (UniformHypergraph.complete 3 (Fin 4)) :=
                hcond.elim (fun hno4 ↦ Or.inl fun e he hc4 ↦
                  hno4 _ (SimplicialComplex.mem_induce_faces_iff.mp he) (by simpa using hc4)) Or.inr
              have hnat := edgeCount_le_of_not_embeds_layer3 (by rw [Fintype.card_coe, hTm]; omega)
                hF_emb (forall_card_le_three_of_cond hcondT hF_emb)
              rw [Fintype.card_coe, hTm] at hnat
              have hmono := extremalNumber_three_mono_of_card_le F
                (le_trans (le_max_left _ _) hm_ge) hm_le
              have hch_mono := Nat.choose_le_choose 2 hm_le
              have h1mul : m ≤ (2 ^ vF + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
              have h2p : 1 ≤ 1 + 2 ^ vF := Nat.le_add_right 1 _
              omega
      have htot := hpeel n (by omega) le_rfl Finset.univ (by simp)
      rw [edgeCount_univ_induce_eq] at htot; exact_mod_cast htot
  have heps : ε * (n.choose 2 : ℝ) ≤ ((2 ^ vF + 1 : ℕ) : ℝ) * (n : ℝ) + (1 + (2 ^ vF : ℝ)) := by
    nlinarith [show (0 : ℝ) ≤ (UniformHypergraph.extremalNumber 3 n F : ℝ) by positivity]
  have hlt2 := const_mul_add_lt_eps_choose_two (by omega : 4 ≤ n)
    (show 0 ≤ ((2 ^ vF + 1 : ℕ) : ℝ) by positivity) (show 0 ≤ 1 + (2 ^ vF : ℝ) by positivity)
    hε hltM
  linarith

private lemma choose_two_m0_le_real {m₀ n : ℕ} (hm0n : m₀ ≤ n) (hn : 1 ≤ n) :
    (m₀.choose 2 : ℝ) ≤ ((m₀ : ℝ) / (n : ℝ)) ^ 2 * (n.choose 2 : ℝ) + (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hch2_n : (n : ℝ) ^ 2 / 2 = (n.choose 2 : ℝ) + (n : ℝ) / 2 := by
    have := choose_two_real_eq hn; linarith
  have hnat : 2 * m₀.choose 2 ≤ m₀ * m₀ := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self m₀).two_dvd).le.trans
      (Nat.mul_le_mul_left m₀ (Nat.sub_le m₀ 1))
  have hreal : (2 : ℝ) * (m₀.choose 2 : ℝ) ≤ (m₀ : ℝ) ^ 2 := by
    exact_mod_cast (by simpa [sq] using hnat : 2 * m₀.choose 2 ≤ m₀ ^ 2)
  let x : ℝ := (m₀ : ℝ) / (n : ℝ)
  have hx1 : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm0n)
  have hsq : (m₀ : ℝ) ^ 2 = x ^ 2 * (n : ℝ) ^ 2 := by dsimp [x]; field_simp [hn_pos.ne']
  have hx2 : x ^ 2 * ((n : ℝ) / 2) ≤ (n : ℝ) / 2 :=
    mul_le_of_le_one_left (by positivity) (by nlinarith [show 0 ≤ x by positivity])
  have hdiv : (m₀.choose 2 : ℝ) ≤ x ^ 2 * ((n : ℝ) ^ 2 / 2) := by linarith
  rw [hch2_n, mul_add] at hdiv; linarith

private lemma augmentedThreeGraph_calc_contradiction
    {n_R m0_R ex3 chn baseVal sumIoc En S α β ε δ twoM : ℝ}
    (hn4 : 4 ≤ n_R) (hm0n : m0_R ≤ n_R) (hm0_0 : 0 ≤ m0_R) (hex3_0 : 0 ≤ ex3)
    (hch2_n : n_R ^ 2 / 2 = chn + n_R / 2) (hEn1 : 1 ≤ En) (hEn_lt : En < 1 + ε / 4)
    (hS_ge1 : 1 ≤ S) (hα_ge : 1 / 2 ≤ α) (hβ_0 : 0 ≤ β) (hε : 0 < ε) (hδ_eq : δ = ε / 4)
    (htwoM_0 : 0 ≤ twoM) (hαS : α * S ≤ En * (ex3 / n_R ^ 2 + 1))
    (hpeel : (1 + ε) * (ex3 + chn) ≤ baseVal + sumIoc)
    (hsum : sumIoc ≤ (α * S) * ((n_R ^ 2 - m0_R ^ 2) / 2) + n_R * (S * (1 / 2 + β) + 1))
    (hbase : baseVal ≤ twoM ∨ baseVal ≤ (m0_R / n_R + 1 / n_R + δ) * ex3 +
      ((m0_R / n_R) ^ 2 * chn + n_R / 2) + m0_R + 1)
    (hn_large : (4 * (twoM + 4 + (1 + ε / 4) * (2 + 4 * β)) + 4) < (ε / 4) * n_R) :
    False := by
  have hn_pos : 0 < n_R := by linarith
  have hchn_0 : 0 ≤ chn := by nlinarith
  have hS_le : S ≤ 2 * En * (ex3 / n_R ^ 2 + 1) := by
    have : (1 / 2 : ℝ) * S ≤ α * S := mul_le_mul_of_nonneg_right hα_ge (by linarith)
    linarith
  let x : ℝ := m0_R / n_R
  have hx0 : 0 ≤ x := div_nonneg hm0_0 hn_pos.le
  have hx1 : x ≤ 1 := (div_le_one hn_pos).mpr hm0n
  have hquad_eq : (n_R ^ 2 - m0_R ^ 2) / 2 = ((1 - x ^ 2) / 2) * n_R ^ 2 := by
    dsimp [x]; field_simp [hn_pos.ne']
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hquad_bound : (α * S) * ((n_R ^ 2 - m0_R ^ 2) / 2) ≤
      En * ((1 - x ^ 2) / 2) * ex3 + En * (1 - x ^ 2) * chn + En * n_R / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hαS
      (mul_nonneg (div_nonneg h1mx2 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg n_R))
    rw [show (En * (ex3 / n_R ^ 2 + 1)) * (((1 - x ^ 2) / 2) * n_R ^ 2) =
        En * ((1 - x ^ 2) / 2) * ex3 + En * (1 - x ^ 2) * (n_R ^ 2 / 2) by
      field_simp [hn_pos.ne'], hch2_n, mul_add] at h1
    have hx2nn : 0 ≤ En * (n_R / 2) * x ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith only [hEn1]) (by linarith only [hn_pos])) (sq_nonneg x)
    rw [hquad_eq]; linarith only [h1, hx2nn,
      show En * (n_R / 2) - En * (1 - x ^ 2) * (n_R / 2) = En * (n_R / 2) * x ^ 2 by ring,
      show En * n_R / 2 = En * (n_R / 2) by ring]
  have hbase_bound : baseVal + En * ((1 - x ^ 2) / 2) * ex3 + En * (1 - x ^ 2) * chn ≤
      twoM + (En + 1 / n_R + δ) * (ex3 + chn) + 2 * n_R + 1 := by
    have hEn_nn : 0 ≤ En := by linarith only [hEn1]
    have h1n : 0 ≤ 1 / n_R := div_nonneg zero_le_one hn_pos.le
    have hδ : 0 ≤ δ := by linarith only [hδ_eq, hε]
    rcases hbase with hb | hb
    · have h1_half : (1 - x ^ 2) / 2 ≤ 1 := by nlinarith
      have h1_one : 1 - x ^ 2 ≤ 1 := by nlinarith
      have h_ex : En * ((1 - x ^ 2) / 2) * ex3 ≤ (En + 1 / n_R + δ) * ex3 :=
        mul_le_mul_of_nonneg_right
          (by linarith only [mul_le_of_le_one_right hEn_nn h1_half, h1n, hδ]) hex3_0
      have h_ch : En * (1 - x ^ 2) * chn ≤ (En + 1 / n_R + δ) * chn :=
        mul_le_mul_of_nonneg_right
          (by linarith only [mul_le_of_le_one_right hEn_nn h1_one, h1n, hδ]) hchn_0
      linarith only [hb, h_ex, h_ch, hn_pos]
    · have hx_sq : x + (1 - x ^ 2) / 2 ≤ 1 := by
        linarith only [sq_nonneg (1 - x), show (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 by ring]
      have hcex : (x + 1 / n_R + δ) + En * ((1 - x ^ 2) / 2) ≤ En + 1 / n_R + δ := by
        linarith only [le_mul_of_one_le_left hx0 hEn1, mul_le_of_le_one_right hEn_nn hx_sq,
          show En * (x + (1 - x ^ 2) / 2) = En * x + En * ((1 - x ^ 2) / 2) by ring]
      have hcch : x ^ 2 + En * (1 - x ^ 2) ≤ En + 1 / n_R + δ := by
        linarith only [le_mul_of_one_le_left (sq_nonneg x) hEn1, h1n, hδ,
          show En * x ^ 2 + En * (1 - x ^ 2) = En by ring]
      change baseVal ≤ (x + 1 / n_R + δ) * ex3 + (x ^ 2 * chn + n_R / 2) + m0_R + 1 at hb
      linarith only [hb, mul_le_mul_of_nonneg_right hcex hex3_0,
        mul_le_mul_of_nonneg_right hcch hchn_0, hm0n, hn_pos, htwoM_0,
        show ((x + 1 / n_R + δ) + En * ((1 - x ^ 2) / 2)) * ex3 =
          (x + 1 / n_R + δ) * ex3 + En * ((1 - x ^ 2) / 2) * ex3 by ring,
        show (x ^ 2 + En * (1 - x ^ 2)) * chn = x ^ 2 * chn + En * (1 - x ^ 2) * chn by ring,
        show (En + 1 / n_R + δ) * (ex3 + chn) =
          (En + 1 / n_R + δ) * ex3 + (En + 1 / n_R + δ) * chn by ring]
  have hch2_ge : n_R ≤ 4 * (chn / n_R) := by
    rw [mul_div_assoc']; exact (le_div_iff₀ hn_pos).mpr (by nlinarith only [hn4, hch2_n])
  let Tval : ℝ := ex3 + chn
  have hTval_pos : 0 < Tval := by
    have : 0 < chn := by nlinarith only [hn4, hch2_n]
    linarith only [hex3_0, this, show Tval = ex3 + chn from rfl]
  have hn_le_T : n_R ≤ 4 * (Tval / n_R) := by
    linarith only [add_div ex3 chn n_R, hch2_ge, div_nonneg hex3_0 hn_pos.le,
      show Tval = ex3 + chn from rfl]
  have hnS_le : n_R * S ≤ 8 * (1 + ε / 4) * (Tval / n_R) := by
    have h1 : n_R * S ≤ 2 * (1 + ε / 4) * (ex3 / n_R + n_R) := by
      have h2 : n_R * (2 * En * (ex3 / n_R ^ 2 + 1)) = 2 * En * (ex3 / n_R + n_R) := by
        field_simp [hn_pos.ne']
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn_lt.le
        (by norm_num : (0 : ℝ) ≤ 2)) (add_nonneg (div_nonneg hex3_0 hn_pos.le) hn_pos.le)
      linarith only [h2, h3, mul_le_mul_of_nonneg_left hS_le hn_pos.le]
    have h2 : ex3 / n_R + n_R ≤ 4 * (Tval / n_R) := by
      linarith only [add_div ex3 chn n_R, hch2_ge, div_nonneg hex3_0 hn_pos.le,
        show Tval = ex3 + chn from rfl]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith only [hε])).trans_eq (by ring))
  let C : ℝ := 4 * (twoM + 4 + (1 + ε / 4) * (2 + 4 * β)) + 4
  have hrem_le : twoM + 2 * n_R + 1 + En * n_R / 2 + n_R * (S * (1 / 2 + β) + 1) ≤
      (C / n_R) * Tval := by
    have hconst_le := le_mul_of_one_le_right (by linarith only [htwoM_0] : 0 ≤ twoM + 1)
      (by linarith only [hn4, hn_le_T] : (1 : ℝ) ≤ 4 * (Tval / n_R))
    have hlin_le := (mul_le_mul_of_nonneg_right
      (by linarith only [hEn1, hEn_lt, hε] : 3 + En / 2 ≤ 3 + (1 + ε / 4)) hn_pos.le).trans
      (mul_le_mul_of_nonneg_left hn_le_T (by linarith only [hε]))
    have hSterm : n_R * S * (1 / 2 + β) ≤ 4 * (1 + ε / 4) * (1 + 2 * β) * (Tval / n_R) := by
      linarith only [mul_le_mul_of_nonneg_right hnS_le (by linarith only [hβ_0] : 0 ≤ 1 / 2 + β),
        show 8 * (1 + ε / 4) * (Tval / n_R) * (1 / 2 + β) =
          4 * (1 + ε / 4) * (1 + 2 * β) * (Tval / n_R) by ring]
    have heps_le : ε * (Tval / n_R) ≤ 4 * (1 + ε / 4) * (1 + 2 * β) * (Tval / n_R) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hε, hβ_0]) (div_nonneg hTval_pos.le hn_pos.le)
    linarith only [hconst_le, hlin_le, hSterm, heps_le,
      show twoM + 2 * n_R + 1 + En * n_R / 2 + n_R * (S * (1 / 2 + β) + 1) =
        (twoM + 1) + (3 + En / 2) * n_R + n_R * S * (1 / 2 + β) by ring,
      show (C / n_R) * Tval = 4 * (twoM + 1) * (Tval / n_R) +
        (3 + (1 + ε / 4)) * (4 * (Tval / n_R)) - ε * (Tval / n_R) +
        4 * (1 + ε / 4) * (1 + 2 * β) * (Tval / n_R) +
        4 * (1 + ε / 4) * (1 + 2 * β) * (Tval / n_R) by dsimp [C]; ring]
  have hC_lt : C / n_R < ε / 4 := (div_lt_iff₀ hn_pos).mpr hn_large
  have h1n_lt : 1 / n_R < ε / 4 := (div_le_div_of_nonneg_right
    (by dsimp [C]; nlinarith only [htwoM_0, hε, hβ_0]) hn_pos.le).trans_lt hC_lt
  have hcomb : (1 + ε) * Tval ≤ (En + 1 / n_R + δ + C / n_R) * Tval := by
    linarith only [hpeel, hsum, hquad_bound, hbase_bound, hrem_le, show Tval = ex3 + chn from rfl,
      show (En + 1 / n_R + δ + C / n_R) * Tval =
        (En + 1 / n_R + δ) * Tval + (C / n_R) * Tval by ring]
  exact lt_irrefl _ (hcomb.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [hEn_lt, h1n_lt, hδ_eq, hC_lt]) hTval_pos))

/-- General augmented `3`-graph Turán theorem for proper `3`-uniform hypergraphs and nonempty
link-attachment sets `A`. -/
theorem theorem_augmentedThreeGraph_general {W : Type*} [Fintype W] [DecidableEq W]
    (F : UniformHypergraph 3 W) (hF : IsProper3Graph F) (A : Finset W) (hA : A.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ H : SimplicialComplex (Fin n),
      (Real.exp 3 * (n : ℝ) ^ (n - 2) / ((n : ℝ) + 3) ^ n) *
          ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n : ℝ) ^ 2) ≥
        (((#A : ℝ) - 1) / (#A : ℝ) +
            (1 / (n : ℝ)) * (((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ))) *
          (1 + ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ)) →
      (1 + ε) * ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n.choose 2 : ℝ)) ≤
        (H.edgeCount : ℝ) →
      ((∀ e ∈ H.faces, #e ≠ 4) ∨ F.Embeds (UniformHypergraph.complete 3 (Fin 4))) →
      (augment3Graph F A).Embeds H := by
  by_cases hA_small : #A ≤ 1
  · obtain ⟨n₀, hn₀2, hn₀⟩ := theorem_augmentedThreeGraph_of_card_le_one F A hA_small ε hε
    exact ⟨n₀, hn₀2, fun n hn H _ hcnt hcond ↦ hn₀ n hn H hcnt hcond⟩
  · have hA2 : 2 ≤ #A := by omega
    let δ : ℝ := ε / 4
    obtain ⟨N₁, _, hN₁⟩ := extremalNumber_le_exp_of_proper hF (by positivity : 0 < δ)
    let M₀ : ℕ := max N₁ (max (Fintype.card W) 4)
    have hM₀_ge4 : 4 ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (tendsto_exp_three_mul_pow_div.eventually (Iio_mem_nhds (by linarith : 1 < 1 + ε / 4)))
    let α : ℝ := ((#A : ℝ) - 1) / (#A : ℝ)
    let β : ℝ := ((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ)
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
    have hα_ge : (1 / 2 : ℝ) ≤ α := by
      dsimp [α]; rw [le_div_iff₀ hA_pos]
      have : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA2
      linarith
    have hα_lt : α < 1 := by dsimp [α]; rw [div_lt_one hA_pos]; linarith
    have hβ_nn : 0 ≤ β := div_nonneg (by
      have : (#A : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Finset.card_le_univ A
      linarith) hA_pos.le
    let C : ℝ := 4 * ((2 : ℝ) ^ M₀ + 4 + (1 + ε / 4) * (2 + 4 * β)) + 4
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 * C / ε)
    refine ⟨max M₀ (max N₂ (max N₃ 4)), by omega, fun n hn H hmaxdeg hcnt hcond ↦ ?_⟩
    by_contra hfree
    have hM₀_le_n : M₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge4 : 4 ≤ n := hM₀_ge4.trans hM₀_le_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let S : ℝ := 1 + ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ)
    have hS_ge1 : 1 ≤ S := by
      have : 0 ≤ ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      linarith
    let En : ℝ := Real.exp 3 * (n : ℝ) ^ n / ((n : ℝ) + 3) ^ n
    have hEn_ge1 : 1 ≤ En := one_le_exp_three_mul_pow_div (by omega)
    have hEn_lt : En < 1 + ε / 4 :=
      hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    let ex3 : ℝ := (UniformHypergraph.extremalNumber 3 n F : ℝ)
    have hRHS_eq : (Real.exp 3 * (n : ℝ) ^ (n - 2) / ((n : ℝ) + 3) ^ n) * (ex3 + (n : ℝ) ^ 2) =
        En * (ex3 / (n : ℝ) ^ 2 + 1) := by
      dsimp [En]; rw [show (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 by
        rw [← pow_add, show n - 2 + 2 = n by omega]]; field_simp [hn_pos.ne']
    have hαS_le : α * S ≤ En * (ex3 / (n : ℝ) ^ 2 + 1) := by
      have h1 : (α + β / (n : ℝ)) * S = (((#A : ℝ) - 1) / (#A : ℝ) +
          (1 / (n : ℝ)) * (((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ))) * S := by
        dsimp [α, β]; ring
      have : 0 ≤ (β / (n : ℝ)) * S := by positivity
      linarith [hmaxdeg]
    obtain ⟨m₀, hm₀M, hm₀n, hpeel⟩ :=
      peeling_bound hA hfree hcond (le_refl S) M₀ hM₀_ge4 n hM₀_le_n Finset.univ (by simp)
    rw [edgeCount_univ_induce_eq] at hpeel
    have hch2_n : (n : ℝ) ^ 2 / 2 = (n.choose 2 : ℝ) + (n : ℝ) / 2 := by
      have := choose_two_real_eq (n := n) (by omega); linarith
    have hsum_ioc : ∑ k ∈ Finset.Ioc m₀ n, ((α * (k : ℝ) + β) * S + 1) ≤
        (α * S) * (((n : ℝ) ^ 2 - (m₀ : ℝ) ^ 2) / 2) + (n : ℝ) * (S * (1 / 2 + β) + 1) := by
      have hrew : ∀ k ∈ Finset.Ioc m₀ n,
          ((α * (k : ℝ) + β) * S + 1) = (α * S) * (k : ℝ) + (β * S + 1) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_Ioc_cast m₀ n hm₀n, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
        show ((n - m₀ : ℕ) : ℝ) = (n : ℝ) - (m₀ : ℝ) by push_cast [hm₀n]; rfl]
      have hS_nn : 0 ≤ S := by linarith
      have h1 := mul_le_mul_of_nonneg_left
        (by have : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀; linarith :
          ((n : ℝ) * ((n : ℝ) + 1) - (m₀ : ℝ) * ((m₀ : ℝ) + 1)) / 2 ≤
            ((n : ℝ) ^ 2 - (m₀ : ℝ) ^ 2) / 2 + (n : ℝ) / 2)
        (mul_nonneg (by linarith only [hα_ge] : 0 ≤ α) hS_nn)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hS_nn hα_lt.le) (by positivity : 0 ≤ (n : ℝ) / 2)
      have h3 := mul_le_mul_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ (m₀ : ℝ) by positivity] : (n : ℝ) - (m₀ : ℝ) ≤ (n : ℝ))
        (by positivity : 0 ≤ β * S + 1)
      linarith
    have hbase : (if m₀ = M₀ then (2 : ℝ) ^ M₀
          else (UniformHypergraph.extremalNumber 3 m₀ F : ℝ) +
            (m₀.choose 2 : ℝ) + (m₀ : ℝ) + 1) ≤ (2 : ℝ) ^ M₀ ∨
        (if m₀ = M₀ then (2 : ℝ) ^ M₀
          else (UniformHypergraph.extremalNumber 3 m₀ F : ℝ) +
            (m₀.choose 2 : ℝ) + (m₀ : ℝ) + 1) ≤
          ((m₀ : ℝ) / (n : ℝ) + 1 / (n : ℝ) + δ) * ex3 +
            (((m₀ : ℝ) / (n : ℝ)) ^ 2 * (n.choose 2 : ℝ) + (n : ℝ) / 2) + (m₀ : ℝ) + 1 := by
      by_cases hm_eq : m₀ = M₀
      · left; simp only [hm_eq, ↓reduceIte, le_refl]
      · right; simp only [hm_eq, ↓reduceIte]
        have hex_m0 := hN₁ m₀ n ((le_max_left _ _).trans hm₀M) hm₀n
        have hch_m0 := choose_two_m0_le_real hm₀n (by omega)
        linarith
    have hn_large :
        4 * ((2 : ℝ) ^ M₀ + 4 + (1 + ε / 4) * (2 + 4 * β)) + 4 < (ε / 4) * (n : ℝ) := by
      have hnN₃ : (N₃ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hn))
      have hC_lt : 4 * C < ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp (hN₃.trans_le hnN₃)]
      dsimp [C] at hC_lt; linarith
    exact augmentedThreeGraph_calc_contradiction
      (by exact_mod_cast hn_ge4) (by exact_mod_cast hm₀n) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hch2_n hEn_ge1 hEn_lt hS_ge1 hα_ge hβ_nn hε rfl
      (by positivity) hαS_le (hcnt.trans hpeel) hsum_ioc hbase hn_large

/-- Specialization of the general augmented `3`-graph Turán theorem to `2`-dimensional simplicial
complexes and nonempty link-attachment sets `A`. -/
theorem theorem_augmentedThreeGraph {W : Type*} [Finite W] [DecidableEq W]
    (F : UniformHypergraph 3 W) (hF : IsProper3Graph F) (A : Finset W) (hA : A.Nonempty)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ H : SimplicialComplex (Fin n), H.HasDim 2 →
      (UniformHypergraph.extremalNumber 3 n F : ℝ) / (n : ℝ) ^ 2 + 1 ≥
        (((#A : ℝ) - 1) / (#A : ℝ) + η) * (1 + (H.maxPairDegree 3 : ℝ) / 2) →
      (1 + ε) * ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n.choose 2 : ℝ)) ≤
        (H.edgeCount : ℝ) →
      (augment3Graph F A).Embeds H := by
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨n₁, _, hn₁⟩ := theorem_augmentedThreeGraph_general F hF A hA ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Fintype.card W : ℝ) / η)
  refine ⟨max n₁ (max N₀ 2), by omega, fun n hn H hdim hdeg hcnt ↦ ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hno4 : ∀ e ∈ H.faces, #e ≠ 4 := fun e he hc4 ↦ by have := hdim.2 e he; omega
  have hmax_sum : 1 + ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) =
      1 + (H.maxPairDegree 3 : ℝ) / 2 := by
    rw [show Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hzero : ∑ i ∈ Finset.Icc 3 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [maxPairDegree_eq_zero_of_forall_card_lt hn2 fun e he ↦ by have := hdim.2 e he; omega]
        simp
    rw [hzero, add_zero]; norm_num
  have hApos : 0 < #A := Finset.card_pos.mpr hA
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hApos
  have hcoeff : (((#A : ℝ) - 1) / (#A : ℝ) +
      (1 / (n : ℝ)) * (((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ))) ≤
      (((#A : ℝ) - 1) / (#A : ℝ) + η) := by
    have hleW : ((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ) ≤ (Fintype.card W : ℝ) := by
      rw [div_le_iff₀ hA_pos]
      nlinarith [show (1 : ℝ) ≤ (#A : ℝ) from Nat.one_le_cast.mpr hApos,
        show (0 : ℝ) ≤ (Fintype.card W : ℝ) by positivity]
    have hN0_lt : (Fintype.card W : ℝ) < η * (n : ℝ) :=
      ((div_lt_iff₀ hη).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN0))).trans_eq (mul_comm _ _)
    have h1 : (1 / (n : ℝ)) * (((Fintype.card W : ℝ) - (#A : ℝ)) / (#A : ℝ)) ≤
        (Fintype.card W : ℝ) / (n : ℝ) := by
      simpa [one_div, div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left hleW (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    linarith [h1.trans ((div_le_iff₀ hn_pos).mpr hN0_lt.le)]
  have hLHS_ge : (UniformHypergraph.extremalNumber 3 n F : ℝ) / (n : ℝ) ^ 2 + 1 ≤
      (Real.exp 3 * (n : ℝ) ^ (n - 2) / ((n : ℝ) + 3) ^ n) *
        ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n : ℝ) ^ 2) := by
    rw [show (Real.exp 3 * (n : ℝ) ^ (n - 2) / ((n : ℝ) + 3) ^ n) *
          ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n : ℝ) ^ 2) =
        (Real.exp 3 * (n : ℝ) ^ n / ((n : ℝ) + 3) ^ n) *
          ((UniformHypergraph.extremalNumber 3 n F : ℝ) / (n : ℝ) ^ 2 + 1) by
        rw [show (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 by
          rw [← pow_add, show n - 2 + 2 = n by omega]]; field_simp [hn_pos.ne']]
    exact le_mul_of_one_le_left (by positivity) (one_le_exp_three_mul_pow_div (by omega))
  refine hn₁ n hn1 H ?_ hcnt (Or.inl hno4)
  rw [hmax_sum]
  exact (mul_le_mul_of_nonneg_right hcoeff
    (by positivity : 0 ≤ 1 + (H.maxPairDegree 3 : ℝ) / 2)).trans (hdeg.trans hLHS_ge)

end Papers.arxiv_2310_01822
