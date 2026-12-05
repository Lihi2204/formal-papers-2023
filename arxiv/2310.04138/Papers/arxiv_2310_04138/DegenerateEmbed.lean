module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.PatternCollection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embedding Degenerate Edge-Colored Patterns into Graph Collections

This module formalizes the robust greedy pattern-embedding lemma for `k`-degenerate edge-colored
pattern graphs in *Universality for transversal Hamilton cycles* under standard Lean axioms.

Given a pattern graph `J` on `W` with a `k`-degeneracy ordering `ord : Fin (Fintype.card W) ≃ W`
whose initial segment is an independent set `I : Finset W` pinned by an injection `f : ↥I ↪ V`, if
every color `G i` has cross-degree at least `(((k - 1 : ℕ) : ℝ) / k + α) * Z.card` from every
vertex of `V` into `Z` (`1 ≤ k`, `α ≤ 1`), `Fintype.card W ≤ α * Z.card / 4`, and a forbidden
subset `U : Finset V` disjoint from `f(I)` satisfies `(U ∩ Z).card ≤ α * Z.card / 4`, then `f`
extends to a `χ`-colored pattern embedding `g : W ↪ V` into `G` mapping `W \ I` into `Z` and
avoiding `U` (`exists_isPatternEmbedding_of_isDegeneracyOrdering`). When `ι` is nonempty, `α ≤ 1`
follows automatically (`exists_isPatternEmbedding_of_isDegeneracyOrdering'`).

## Main declarations

- `Papers.arxiv_2310_04138.card_commonCrossNeighbors_ge`: lower bound `α * Z.card` on the common
  cross-neighborhood in `Z` of at most `k` colored degree constraints.
- `Papers.arxiv_2310_04138.exists_partial_isPatternEmbedding_along_ordering`: prefix-by-prefix
  inductive extension of a partial pattern embedding along a `k`-degeneracy ordering.
- `Papers.arxiv_2310_04138.exists_isPatternEmbedding_of_isDegeneracyOrdering`,
  `Papers.arxiv_2310_04138.exists_isPatternEmbedding_of_isDegeneracyOrdering'`: full pattern
  embedding theorem extending an injection on an independent initial segment `I` into `Z \ U`.
- `Papers.arxiv_2310_04138.exists_isPatternEmbedding_of_collectionMinDegree`: whole-graph
  specialization (`Z = Finset.univ`) under
  `(((k - 1 : ℕ) : ℝ) / k + α) * Fintype.card V ≤ collectionMinDegree G`.
- `Papers.arxiv_2310_04138.exists_cherry_avoiding_of_crossDegree`: cherry connection special
  case (`k = 2`).
- `Papers.arxiv_2310_04138.bipartiteFinFour`,
  `Papers.arxiv_2310_04138.not_exists_isPatternEmbedding_completeGraph_three_bipartite_fin_four`
  and `Papers.arxiv_2310_04138.exists_isPatternEmbedding_pathGraph_three_fin_twentyEight`:
  concrete sharpness and positive witnesses on `Fin 4` and `Fin 28`.

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:
- `\label{lemma:degenk}` (lines 469–497): `card_commonCrossNeighbors_ge`,
  `exists_partial_isPatternEmbedding_along_ordering`,
  `exists_isPatternEmbedding_of_isDegeneracyOrdering`,
  `exists_isPatternEmbedding_of_isDegeneracyOrdering'`,
  `exists_isPatternEmbedding_of_collectionMinDegree`, `exists_cherry_avoiding_of_crossDegree`,
  `bipartiteFinFour`, `not_exists_isPatternEmbedding_completeGraph_three_bipartite_fin_four`,
  `exists_isPatternEmbedding_pathGraph_three_fin_twentyEight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph

/-! ### 1. Common Cross-Neighborhood Lower Bound -/

section CommonCrossNeighbors

variable {V ι β : Type*}

private lemma card_filter_forall_add_sum_sdiff [DecidableEq V]
    (Z : Finset V) (S : Finset β) (A : β → Finset V)
    [DecidablePred (fun z ↦ ∀ x ∈ S, z ∈ A x)] :
    Z.card ≤ (Z.filter (fun z ↦ ∀ x ∈ S, z ∈ A x)).card + ∑ x ∈ S, (Z \ A x).card := by
  classical
  have hpart : Z.card =
      (Z.filter (fun z ↦ ∀ x ∈ S, z ∈ A x)).card +
        (Z.filter (fun z ↦ ¬ ∀ x ∈ S, z ∈ A x)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hsub : Z.filter (fun z ↦ ¬ ∀ x ∈ S, z ∈ A x) ⊆ S.biUnion (fun x ↦ Z \ A x) := by
    intro z hz
    simp only [Finset.mem_filter] at hz
    rcases hz with ⟨hzZ, hnot⟩
    push Not at hnot
    rcases hnot with ⟨x, hxS, hxnot⟩
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_sdiff.mpr ⟨hzZ, hxnot⟩⟩
  calc
    Z.card = (Z.filter (fun z ↦ ∀ x ∈ S, z ∈ A x)).card +
        (Z.filter (fun z ↦ ¬ ∀ x ∈ S, z ∈ A x)).card := hpart
    _ ≤ (Z.filter (fun z ↦ ∀ x ∈ S, z ∈ A x)).card + (S.biUnion (fun x ↦ Z \ A x)).card :=
      Nat.add_le_add_left (Finset.card_le_card hsub) _
    _ ≤ (Z.filter (fun z ↦ ∀ x ∈ S, z ∈ A x)).card + ∑ x ∈ S, (Z \ A x).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

/-- Given at most `k` colored adjacency constraints `(c x, u x)` indexed by `x ∈ S` (`1 ≤ k`) and
cross-degree at least `(((k - 1 : ℕ) : ℝ) / k + α) * Z.card` in every color `c x`, at least
`α * Z.card` vertices `z ∈ Z` satisfy `(G (c x)).Adj (u x) z` simultaneously for all `x ∈ S`
(for `α ≤ 1`). -/
lemma card_commonCrossNeighbors_ge
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (Z : Finset V) (S : Finset β) (c : β → ι) (u : β → V)
    [DecidablePred (fun z ↦ ∀ x ∈ S, (G (c x)).Adj (u x) z)]
    {k : ℕ} {α : ℝ} (hk : 1 ≤ k) (hα_le : α ≤ 1) (hS : S.card ≤ k)
    (hdeg : ∀ x ∈ S, (((k - 1 : ℕ) : ℝ) / k + α) * Z.card ≤ (G (c x)).crossDegree Z (u x)) :
    α * Z.card ≤ (Z.filter (fun z ↦ ∀ x ∈ S, (G (c x)).Adj (u x) z)).card := by
  classical
  let pred : V → Prop := fun z ↦ ∀ x ∈ S, z ∈ (G (c x)).crossNeighbors Z (u x)
  have h1 := card_filter_forall_add_sum_sdiff Z S (fun x ↦ (G (c x)).crossNeighbors Z (u x))
  have hfilter_eq :
      Z.filter pred = Z.filter (fun z ↦ ∀ x ∈ S, (G (c x)).Adj (u x) z) := by
    ext z
    simp only [pred, Finset.mem_filter, mem_crossNeighbors_iff]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun x hx ↦ (h x hx).2⟩,
      fun ⟨hz, h⟩ ↦ ⟨hz, fun x hx ↦ ⟨hz, h x hx⟩⟩⟩
  change Z.card ≤ (Z.filter pred).card + _ at h1
  rw [hfilter_eq] at h1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub hk : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
  have hcalc : (((k - 1 : ℕ) : ℝ) / k + α) + (1 / (k : ℝ) - α) = 1 := by
    rw [hk_sub]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
    ring
  by_cases hSne : S.Nonempty
  · rcases hSne with ⟨x0, hx0⟩
    have hsdiff : ∀ x ∈ S, (((Z \ (G (c x)).crossNeighbors Z (u x)).card : ℕ) : ℝ) ≤
        (1 / (k : ℝ) - α) * Z.card := by
      intro x hx
      have hsub : (G (c x)).crossNeighbors Z (u x) ⊆ Z := fun z hz ↦
        ((G (c x)).mem_crossNeighbors_iff Z (u x) z).mp hz |>.1
      have hcard_sdiff :
          (Z \ (G (c x)).crossNeighbors Z (u x)).card +
            (G (c x)).crossDegree Z (u x) = Z.card := by
        rw [crossDegree_def, Finset.card_sdiff_add_card_eq_card hsub]
      have hcard_real :
          ((Z \ (G (c x)).crossNeighbors Z (u x)).card : ℝ) +
            ((G (c x)).crossDegree Z (u x) : ℝ) = (Z.card : ℝ) := by
        exact_mod_cast hcard_sdiff
      have hdeg_x := hdeg x hx
      have hmul : ((((k - 1 : ℕ) : ℝ) / k + α) + (1 / (k : ℝ) - α)) * Z.card = 1 * Z.card := by
        rw [hcalc]
      linarith
    have hnonneg : 0 ≤ (1 / (k : ℝ) - α) * Z.card :=
      le_trans (Nat.cast_nonneg _) (hsdiff x0 hx0)
    have hsum :
        (∑ x ∈ S, ((Z \ (G (c x)).crossNeighbors Z (u x)).card : ℝ)) ≤
          (k : ℝ) * ((1 / (k : ℝ) - α) * Z.card) := by
      calc
        (∑ x ∈ S, ((Z \ (G (c x)).crossNeighbors Z (u x)).card : ℝ))
            ≤ ∑ _x ∈ S, ((1 / (k : ℝ) - α) * Z.card) := Finset.sum_le_sum hsdiff
        _ = (S.card : ℝ) * ((1 / (k : ℝ) - α) * Z.card) := by simp
        _ ≤ (k : ℝ) * ((1 / (k : ℝ) - α) * Z.card) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hnonneg
    have h1_real :
        (Z.card : ℝ) ≤
          ((Z.filter (fun z ↦ ∀ x ∈ S, (G (c x)).Adj (u x) z)).card : ℝ) +
            ∑ x ∈ S, ((Z \ (G (c x)).crossNeighbors Z (u x)).card : ℝ) := by
      exact_mod_cast h1
    have hprod : (k : ℝ) * ((1 / (k : ℝ) - α) * Z.card) = (1 - (k : ℝ) * α) * Z.card := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hZ_nonneg : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true_of_mem]
    have hZ_nonneg : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    nlinarith

end CommonCrossNeighbors

/-! ### 2. Prefix Induction and Degenerate Pattern Embedding -/

section RelativeDegenerateEmbed

variable {V W ι : Type*} [Fintype W] [DecidableEq V]

private lemma partial_extend_mem_initial
    {G : ι → SimpleGraph V} {Z : Finset V} {J : SimpleGraph W}
    {χ : J.edgeSet → ι} {I : Finset W} {f : ↥I ↪ V} {U : Finset V}
    {ord : Fin (Fintype.card W) ≃ W}
    (hUf : Disjoint U (Finset.univ.image f))
    (hI_indep : J.IsIndepSet (I : Set W))
    (hI_init : ∀ i j : Fin (Fintype.card W), j < i → ord i ∈ I → ord j ∈ I)
    {m : ℕ} (hm_lt : m < Fintype.card W) (hmI : ord ⟨m, hm_lt⟩ ∈ I)
    (g₀ : Fin m ↪ V)
    (hg₀_adj : ∀ (a b : Fin m) (h : J.Adj (ord ⟨a.val, by omega⟩) (ord ⟨b.val, by omega⟩)),
      (G (χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), h⟩)).Adj (g₀ a) (g₀ b))
    (hg₀_pin : ∀ (a : Fin m) (ha : ord ⟨a.val, by omega⟩ ∈ I),
      g₀ a = f ⟨ord ⟨a.val, by omega⟩, ha⟩)
    (hg₀_Z : ∀ (a : Fin m), ord ⟨a.val, by omega⟩ ∉ I → g₀ a ∈ Z)
    (hg₀_U : ∀ (a : Fin m), g₀ a ∉ U) :
    ∃ g : Fin (m + 1) ↪ V,
      (∀ (a b : Fin (m + 1)) (h : J.Adj (ord ⟨a.val, by omega⟩) (ord ⟨b.val, by omega⟩)),
        (G (χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), h⟩)).Adj (g a) (g b)) ∧
      (∀ (a : Fin (m + 1)) (ha : ord ⟨a.val, by omega⟩ ∈ I),
        g a = f ⟨ord ⟨a.val, by omega⟩, ha⟩) ∧
      (∀ (a : Fin (m + 1)), ord ⟨a.val, by omega⟩ ∉ I → g a ∈ Z) ∧
      (∀ (a : Fin (m + 1)), g a ∉ U) := by
  classical
  let idx_m : Fin (Fintype.card W) := ⟨m, hm_lt⟩
  let v_m : V := f ⟨ord idx_m, hmI⟩
  have hvm_not_used : ∀ a : Fin m, g₀ a ≠ v_m := by
    intro a hcontra
    let idx_a : Fin (Fintype.card W) := ⟨a.val, by omega⟩
    have haI : ord idx_a ∈ I := hI_init idx_m idx_a (Fin.mk_lt_mk.mpr a.isLt) hmI
    rw [hg₀_pin a haI] at hcontra
    have heq_idx : idx_a = idx_m := ord.injective (congrArg Subtype.val (f.injective hcontra))
    exact absurd (congrArg Fin.val heq_idx) (Nat.ne_of_lt a.isLt)
  have hvm_not_U : v_m ∉ U :=
    Finset.disjoint_right.mp hUf (Finset.mem_image.mpr ⟨⟨ord idx_m, hmI⟩, Finset.mem_univ _, rfl⟩)
  let g_fun : Fin (m + 1) → V := fun a ↦ if h : a.val < m then g₀ ⟨a.val, h⟩ else v_m
  have hg_inj : Function.Injective g_fun := by
    intro a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (g₀.injective hab))
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hab
      exact (hvm_not_used ⟨a.val, ha⟩ hab).elim
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hab
      exact (hvm_not_used ⟨b.val, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)
  refine ⟨⟨g_fun, hg_inj⟩, ?_, ?_, ?_, ?_⟩
  · intro a b hadj
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, hb, ↓reduceDIte]
      exact hg₀_adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ hadj
    · have hb_eq : (⟨b.val, by omega⟩ : Fin (Fintype.card W)) = idx_m :=
        Fin.ext (by simp only [idx_m]; omega)
      have haI : ord ⟨a.val, by omega⟩ ∈ I := hI_init idx_m _ (Fin.mk_lt_mk.mpr ha) hmI
      exact (hI_indep haI (hb_eq.symm ▸ hmI) hadj.ne hadj).elim
    · have ha_eq : (⟨a.val, by omega⟩ : Fin (Fintype.card W)) = idx_m :=
        Fin.ext (by simp only [idx_m]; omega)
      have hbI : ord ⟨b.val, by omega⟩ ∈ I := hI_init idx_m _ (Fin.mk_lt_mk.mpr hb) hmI
      exact (hI_indep (ha_eq.symm ▸ hmI) hbI hadj.ne hadj).elim
    · have hab_val : a.val = b.val := by omega
      exact (hadj.ne (congrArg ord (Fin.ext hab_val))).elim
  · intro a haI
    simp only [Function.Embedding.coeFn_mk, g_fun]
    by_cases ha : a.val < m
    · simp only [ha, ↓reduceDIte]; exact hg₀_pin ⟨a.val, ha⟩ haI
    · simp only [ha, ↓reduceDIte, v_m]
      have ha_eq : idx_m = ⟨a.val, by omega⟩ := Fin.ext (by simp only [idx_m]; omega)
      congr 1
      exact Subtype.ext (congrArg ord ha_eq)
  · intro a ha_notI
    by_cases ha : a.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]
      exact hg₀_Z ⟨a.val, ha⟩ ha_notI
    · have ha_eq : (⟨a.val, by omega⟩ : Fin (Fintype.card W)) = idx_m :=
        Fin.ext (by simp only [idx_m]; omega)
      exact (ha_notI (ha_eq.symm ▸ hmI)).elim
  · intro a
    by_cases ha : a.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]; exact hg₀_U ⟨a.val, ha⟩
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]; exact hvm_not_U

private lemma partial_extend_notMem_initial
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {Z : Finset V} {J : SimpleGraph W}
    {χ : J.edgeSet → ι} {I : Finset W} {f : ↥I ↪ V} {U : Finset V}
    {k : ℕ} {ord : Fin (Fintype.card W) ≃ W} {α : ℝ}
    (hk : 1 ≤ k) (hα_le : α ≤ 1)
    (hW : (Fintype.card W : ℝ) ≤ α * Z.card / 4)
    (hUZ : ((U ∩ Z).card : ℝ) ≤ α * Z.card / 4)
    (hord : J.IsDegeneracyOrdering k ord)
    (hdeg : ∀ (i : ι) (v : V), (((k - 1 : ℕ) : ℝ) / k + α) * Z.card ≤ (G i).crossDegree Z v)
    {m : ℕ} (hm : m + 1 ≤ Fintype.card W) (hmI : ord ⟨m, Nat.lt_of_succ_le hm⟩ ∉ I)
    (g₀ : Fin m ↪ V)
    (hg₀_adj : ∀ (a b : Fin m) (h : J.Adj (ord ⟨a.val, by omega⟩) (ord ⟨b.val, by omega⟩)),
      (G (χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), h⟩)).Adj (g₀ a) (g₀ b))
    (hg₀_pin : ∀ (a : Fin m) (ha : ord ⟨a.val, by omega⟩ ∈ I),
      g₀ a = f ⟨ord ⟨a.val, by omega⟩, ha⟩)
    (hg₀_Z : ∀ (a : Fin m), ord ⟨a.val, by omega⟩ ∉ I → g₀ a ∈ Z)
    (hg₀_U : ∀ (a : Fin m), g₀ a ∉ U) :
    ∃ g : Fin (m + 1) ↪ V,
      (∀ (a b : Fin (m + 1)) (h : J.Adj (ord ⟨a.val, by omega⟩) (ord ⟨b.val, by omega⟩)),
        (G (χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), h⟩)).Adj (g a) (g b)) ∧
      (∀ (a : Fin (m + 1)) (ha : ord ⟨a.val, by omega⟩ ∈ I),
        g a = f ⟨ord ⟨a.val, by omega⟩, ha⟩) ∧
      (∀ (a : Fin (m + 1)), ord ⟨a.val, by omega⟩ ∉ I → g a ∈ Z) ∧
      (∀ (a : Fin (m + 1)), g a ∉ U) := by
  classical
  let idx_m : Fin (Fintype.card W) := ⟨m, Nat.lt_of_succ_le hm⟩
  let S_prev : Finset (Fin m) :=
    Finset.univ.filter (fun a : Fin m ↦ J.Adj (ord ⟨a.val, by omega⟩) (ord idx_m))
  have hS_prev_le : S_prev.card ≤ k := by
    have hsub : S_prev.image (fun a : Fin m ↦ (⟨a.val, by omega⟩ : Fin (Fintype.card W))) ⊆
        J.earlierNeighborFinset ord idx_m := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      exact mem_earlierNeighborFinset.mpr ⟨Fin.mk_lt_mk.mpr a.isLt, (Finset.mem_filter.mp ha).2⟩
    have hinj : Function.Injective
        (fun a : Fin m ↦ (⟨a.val, by omega⟩ : Fin (Fintype.card W))) :=
      fun _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (Fintype.card W) → ℕ) hab)
    calc
      S_prev.card =
          (S_prev.image (fun a : Fin m ↦ (⟨a.val, by omega⟩ : Fin (Fintype.card W)))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (J.earlierNeighborFinset ord idx_m).card := Finset.card_le_card hsub
      _ ≤ k := (isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord) idx_m
  let S_sub : Finset {a : Fin m // a ∈ S_prev} := S_prev.attach
  have hS_sub_le : S_sub.card ≤ k := by
    simpa only [S_sub, Finset.card_attach] using hS_prev_le
  let c_sub : {a : Fin m // a ∈ S_prev} → ι := fun x ↦
    χ ⟨s(ord ⟨x.1.val, by omega⟩, ord idx_m), (Finset.mem_filter.mp x.2).2⟩
  let u_sub : {a : Fin m // a ∈ S_prev} → V := fun x ↦ g₀ x.1
  let Cand : Finset V := Z.filter (fun z ↦ ∀ x ∈ S_sub, (G (c_sub x)).Adj (u_sub x) z)
  have hCand_ge : α * Z.card ≤ (Cand.card : ℝ) :=
    card_commonCrossNeighbors_ge G Z S_sub c_sub u_sub hk hα_le hS_sub_le
      (fun x _ ↦ hdeg (c_sub x) (u_sub x))
  let Bad : Finset V := (U ∩ Z) ∪ Finset.univ.image g₀
  have hBad_le : (Bad.card : ℝ) < Cand.card := by
    have hBad_nat : Bad.card ≤ (U ∩ Z).card + m := by
      calc
        Bad.card ≤ (U ∩ Z).card + (Finset.univ.image g₀).card := Finset.card_union_le _ _
        _ ≤ (U ∩ Z).card + (Finset.univ : Finset (Fin m)).card :=
          Nat.add_le_add_left Finset.card_image_le _
        _ = (U ∩ Z).card + m := by simp
    have hBad_real : (Bad.card : ℝ) ≤ ((U ∩ Z).card : ℝ) + (m : ℝ) := by exact_mod_cast hBad_nat
    have hm_real : (m : ℝ) + 1 ≤ Fintype.card W := by exact_mod_cast hm
    linarith
  have hCand_sdiff_pos : 0 < (Cand \ Bad).card := by
    have hlt_nat : (Cand ∩ Bad).card < Cand.card :=
      Nat.lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) (Nat.cast_lt.mp hBad_le)
    have hsdiff_eq := Finset.card_sdiff_add_card_inter Cand Bad
    omega
  obtain ⟨v_m, hv_m⟩ := Finset.card_pos.mp hCand_sdiff_pos
  rcases Finset.mem_sdiff.mp hv_m with ⟨hv_Cand, hv_notBad⟩
  have hv_Z : v_m ∈ Z := (Finset.mem_filter.mp hv_Cand).1
  have hv_adj : ∀ x ∈ S_sub, (G (c_sub x)).Adj (u_sub x) v_m :=
    (Finset.mem_filter.mp hv_Cand).2
  have hv_notU : v_m ∉ U := fun h ↦
    hv_notBad (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hv_Z⟩))
  have hv_notUsed : ∀ a : Fin m, g₀ a ≠ v_m := fun a hcontra ↦
    hv_notBad (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hcontra⟩))
  let g_fun : Fin (m + 1) → V := fun a ↦ if h : a.val < m then g₀ ⟨a.val, h⟩ else v_m
  have hg_inj : Function.Injective g_fun := by
    intro a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (g₀.injective hab))
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hab; exact (hv_notUsed ⟨a.val, ha⟩ hab).elim
    · simp only [g_fun, ha, hb, ↓reduceDIte] at hab; exact (hv_notUsed ⟨b.val, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)
  refine ⟨⟨g_fun, hg_inj⟩, ?_, ?_, ?_, ?_⟩
  · intro a b hadj
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, hb, ↓reduceDIte]
      exact hg₀_adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ hadj
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, hb, ↓reduceDIte]
      have hb_eq : (⟨b.val, by omega⟩ : Fin (Fintype.card W)) = idx_m :=
        Fin.ext (by simp only [idx_m]; omega)
      have ha_mem : (⟨a.val, ha⟩ : Fin m) ∈ S_prev :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_eq ▸ hadj⟩
      have hstep := hv_adj ⟨⟨a.val, ha⟩, ha_mem⟩ (Finset.mem_attach _ _)
      have hcol :
          c_sub ⟨⟨a.val, ha⟩, ha_mem⟩ =
            χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), hadj⟩ := by
        simp only [c_sub]; congr 1; ext; simp only [hb_eq]
      rwa [hcol] at hstep
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, hb, ↓reduceDIte]
      have ha_eq : (⟨a.val, by omega⟩ : Fin (Fintype.card W)) = idx_m :=
        Fin.ext (by simp only [idx_m]; omega)
      have hb_mem : (⟨b.val, hb⟩ : Fin m) ∈ S_prev :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha_eq ▸ hadj).symm⟩
      have hstep := (hv_adj ⟨⟨b.val, hb⟩, hb_mem⟩ (Finset.mem_attach _ _)).symm
      have hcol :
          c_sub ⟨⟨b.val, hb⟩, hb_mem⟩ =
            χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), hadj⟩ := by
        simp only [c_sub]; congr 1; ext; simp only [ha_eq, Sym2.eq_swap]
      rwa [hcol] at hstep
    · have hab_val : a.val = b.val := by omega
      exact (hadj.ne (congrArg ord (Fin.ext hab_val))).elim
  · intro a haI
    by_cases ha : a.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]
      exact hg₀_pin ⟨a.val, ha⟩ haI
    · have ha_val : a.val = m := by omega
      have ha_eq : (⟨a.val, by omega⟩ : Fin (Fintype.card W)) = ⟨m, Nat.lt_of_succ_le hm⟩ :=
        Fin.ext ha_val
      exact (hmI (ha_eq ▸ haI)).elim
  · intro a ha_notI
    by_cases ha : a.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]
      exact hg₀_Z ⟨a.val, ha⟩ ha_notI
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]; exact hv_Z
  · intro a
    by_cases ha : a.val < m
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]; exact hg₀_U ⟨a.val, ha⟩
    · simp only [Function.Embedding.coeFn_mk, g_fun, ha, ↓reduceDIte]; exact hv_notU

/-- Inductive prefix-extension lemma: along a `k`-degeneracy ordering `ord` of `J` with an
independent initial segment `I`, for every `m ≤ Fintype.card W` there exists an injective
embedding of the first `m` vertices `Fin m → V` respecting `f` on `I`, landing in `Z` outside `I`,
avoiding `U`, and realizing all `χ`-colored edges among the first `m` vertices. -/
lemma exists_partial_isPatternEmbedding_along_ordering
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (Z : Finset V) (J : SimpleGraph W)
    (χ : J.edgeSet → ι) (I : Finset W) (f : ↥I ↪ V) (U : Finset V)
    {k : ℕ} {ord : Fin (Fintype.card W) ≃ W} {α : ℝ}
    (hk : 1 ≤ k) (hα_le : α ≤ 1)
    (hW : (Fintype.card W : ℝ) ≤ α * Z.card / 4)
    (hUZ : ((U ∩ Z).card : ℝ) ≤ α * Z.card / 4)
    (hUf : Disjoint U (Finset.univ.image f))
    (hI_indep : J.IsIndepSet (I : Set W))
    (hI_init : ∀ i j : Fin (Fintype.card W), j < i → ord i ∈ I → ord j ∈ I)
    (hord : J.IsDegeneracyOrdering k ord)
    (hdeg : ∀ (i : ι) (v : V), (((k - 1 : ℕ) : ℝ) / k + α) * Z.card ≤ (G i).crossDegree Z v) :
    ∀ (m : ℕ) (hm : m ≤ Fintype.card W),
      ∃ g : Fin m ↪ V,
        (∀ (a b : Fin m) (h : J.Adj (ord ⟨a.val, by omega⟩) (ord ⟨b.val, by omega⟩)),
          (G (χ ⟨s(ord ⟨a.val, by omega⟩, ord ⟨b.val, by omega⟩), h⟩)).Adj (g a) (g b)) ∧
        (∀ (a : Fin m) (ha : ord ⟨a.val, by omega⟩ ∈ I),
          g a = f ⟨ord ⟨a.val, by omega⟩, ha⟩) ∧
        (∀ (a : Fin m), ord ⟨a.val, by omega⟩ ∉ I → g a ∈ Z) ∧
        (∀ (a : Fin m), g a ∉ U) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun a ↦ a.elim0, fun a ↦ a.elim0,
      fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < Fintype.card W := Nat.lt_of_succ_le hm
    obtain ⟨g₀, hg₀_adj, hg₀_pin, hg₀_Z, hg₀_U⟩ := ih (le_of_lt hm_lt)
    by_cases hmI : ord ⟨m, hm_lt⟩ ∈ I
    · exact partial_extend_mem_initial hUf hI_indep hI_init hm_lt hmI g₀
        hg₀_adj hg₀_pin hg₀_Z hg₀_U
    · exact partial_extend_notMem_initial G hk hα_le hW hUZ hord hdeg hm hmI g₀
        hg₀_adj hg₀_pin hg₀_Z hg₀_U

/-- **Degenerate Pattern Embedding Lemma**: Let `G : ι → SimpleGraph V` be a collection of simple
graphs and `Z ⊆ V` a finite vertex subset into which every graph `G i` has cross-degree at least
`(((k - 1 : ℕ) : ℝ) / k + α) * Z.card` (`1 ≤ k`, `α ≤ 1`). Let `J` be a pattern graph on at most
`α * Z.card / 4` vertices with edge-coloring `χ : J.edgeSet → ι`, independent set `I : Finset W`
pinned by an injection `f : ↥I ↪ V`, and a `k`-degeneracy ordering `ord` with initial segment `I`.
For any forbidden set `U : Finset V` disjoint from `f(I)` with `(U ∩ Z).card ≤ α * Z.card / 4`,
`f` extends to a `χ`-colored pattern embedding `g : W ↪ V` into `G` mapping `W \ I` into `Z` and
avoiding `U`. (Note: `|W| ≤ α * Z.card / 4` automatically implies `0 < α` whenever `W` is
nonempty.) -/
theorem exists_isPatternEmbedding_of_isDegeneracyOrdering
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (Z : Finset V) (J : SimpleGraph W)
    (χ : J.edgeSet → ι) (I : Finset W) (f : ↥I ↪ V) (U : Finset V)
    {k : ℕ} {ord : Fin (Fintype.card W) ≃ W} {α : ℝ}
    (hk : 1 ≤ k) (hα_le : α ≤ 1)
    (hW : (Fintype.card W : ℝ) ≤ α * Z.card / 4)
    (hUZ : ((U ∩ Z).card : ℝ) ≤ α * Z.card / 4)
    (hUf : Disjoint U (Finset.univ.image f))
    (hI_indep : J.IsIndepSet (I : Set W))
    (hI_init : ∀ i j : Fin (Fintype.card W), j < i → ord i ∈ I → ord j ∈ I)
    (hord : J.IsDegeneracyOrdering k ord)
    (hdeg : ∀ (i : ι) (v : V), (((k - 1 : ℕ) : ℝ) / k + α) * Z.card ≤ (G i).crossDegree Z v) :
    ∃ g : W ↪ V,
      IsPatternEmbedding G J χ g ∧
        (∀ x : ↥I, g x.1 = f x) ∧
        (∀ w : W, w ∉ I → g w ∈ Z) ∧
        (∀ w : W, g w ∉ U) := by
  obtain ⟨g_fin, hg_adj, hg_pin, hg_Z, hg_U⟩ :=
    exists_partial_isPatternEmbedding_along_ordering G Z J χ I f U hk hα_le hW hUZ hUf
      hI_indep hI_init hord hdeg (Fintype.card W) le_rfl
  let g : W ↪ V := ord.symm.toEmbedding.trans g_fin
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [isPatternEmbedding_iff]
    intro u v hadj
    let a := ord.symm u
    let b := ord.symm v
    have hu : ord ⟨a.val, a.isLt⟩ = u := ord.apply_symm_apply u
    have hv : ord ⟨b.val, b.isLt⟩ = v := ord.apply_symm_apply v
    have hadj_ab : J.Adj (ord ⟨a.val, a.isLt⟩) (ord ⟨b.val, b.isLt⟩) := by
      rwa [hu, hv]
    have hstep := hg_adj a b hadj_ab
    have hcol :
        (⟨s(ord ⟨a.val, a.isLt⟩, ord ⟨b.val, b.isLt⟩), hadj_ab⟩ : J.edgeSet) =
          ⟨s(u, v), hadj⟩ := by
      ext
      simp only [hu, hv]
    rwa [hcol] at hstep
  · intro x
    let a := ord.symm x.1
    have hx : ord ⟨a.val, a.isLt⟩ = x.1 := ord.apply_symm_apply x.1
    have haI : ord ⟨a.val, a.isLt⟩ ∈ I := hx.symm ▸ x.2
    have hpin := hg_pin a haI
    change g_fin a = f x
    rw [hpin]
    congr 1
    exact Subtype.ext hx
  · intro w hw
    let a := ord.symm w
    have hw_eq : ord ⟨a.val, a.isLt⟩ = w := ord.apply_symm_apply w
    exact hg_Z a (hw_eq.symm ▸ hw)
  · intro w
    exact hg_U (ord.symm w)

/-- Variant of `exists_isPatternEmbedding_of_isDegeneracyOrdering` for nonempty color index types
`[Nonempty ι]` that omits `(hα_le : α ≤ 1)`, deducing `α ≤ 1` automatically whenever `Z` is
nonempty (and handling `Z = ∅` directly when `W` is empty). -/
theorem exists_isPatternEmbedding_of_isDegeneracyOrdering' [Nonempty ι]
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (Z : Finset V) (J : SimpleGraph W)
    (χ : J.edgeSet → ι) (I : Finset W) (f : ↥I ↪ V) (U : Finset V)
    {k : ℕ} {ord : Fin (Fintype.card W) ≃ W} {α : ℝ}
    (hk : 1 ≤ k)
    (hW : (Fintype.card W : ℝ) ≤ α * Z.card / 4)
    (hUZ : ((U ∩ Z).card : ℝ) ≤ α * Z.card / 4)
    (hUf : Disjoint U (Finset.univ.image f))
    (hI_indep : J.IsIndepSet (I : Set W))
    (hI_init : ∀ i j : Fin (Fintype.card W), j < i → ord i ∈ I → ord j ∈ I)
    (hord : J.IsDegeneracyOrdering k ord)
    (hdeg : ∀ (i : ι) (v : V), (((k - 1 : ℕ) : ℝ) / k + α) * Z.card ≤ (G i).crossDegree Z v) :
    ∃ g : W ↪ V,
      IsPatternEmbedding G J χ g ∧
        (∀ x : ↥I, g x.1 = f x) ∧
        (∀ w : W, w ∉ I → g w ∈ Z) ∧
        (∀ w : W, g w ∉ U) := by
  by_cases hZ : Z.Nonempty
  · rcases ‹Nonempty ι› with ⟨i0⟩
    have hα_le : α ≤ 1 := by
      have hdeg0 := hdeg i0 hZ.choose
      have hle_Z : ((G i0).crossDegree Z hZ.choose : ℝ) ≤ Z.card :=
        Nat.cast_le.mpr ((G i0).crossDegree_le_card Z hZ.choose)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hdiv_nonneg : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / k :=
        div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hZ_pos : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hZ.card_pos
      nlinarith
    exact exists_isPatternEmbedding_of_isDegeneracyOrdering G Z J χ I f U hk hα_le hW hUZ hUf
      hI_indep hI_init hord hdeg
  · rw [Finset.not_nonempty_iff_eq_empty] at hZ
    subst hZ
    simp only [Finset.card_empty, CharP.cast_eq_zero, mul_zero, zero_div] at hW
    have hW0 : Fintype.card W = 0 := by
      have hle0 : (Fintype.card W : ℝ) ≤ 0 := hW
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    refine ⟨⟨isEmptyElim, fun w ↦ isEmptyElim w⟩,
      (isPatternEmbedding_iff _ _ _ _).mpr (fun u ↦ isEmptyElim u),
      fun x ↦ isEmptyElim x.1, fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w⟩

end RelativeDegenerateEmbed

/-! ### 3. Whole-Graph Specialization and Cherry Connection -/

section WholeGraphAndCherry

/-- Whole-graph specialization (`Z = Finset.univ`) of
`exists_isPatternEmbedding_of_isDegeneracyOrdering` under the collection minimum-degree hypothesis
`(((k - 1 : ℕ) : ℝ) / k + α) * Fintype.card V ≤ collectionMinDegree G`, avoiding `U \ f(I)` when
`U.card ≤ α * Fintype.card V / 4`. -/
theorem exists_isPatternEmbedding_of_collectionMinDegree {V W ι : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (J : SimpleGraph W)
    (χ : J.edgeSet → ι) (I : Finset W) (f : ↥I ↪ V) (U : Finset V)
    {k : ℕ} {ord : Fin (Fintype.card W) ≃ W} {α : ℝ}
    (hk : 1 ≤ k)
    (hW : (Fintype.card W : ℝ) ≤ α * Fintype.card V / 4)
    (hU : (U.card : ℝ) ≤ α * Fintype.card V / 4)
    (hI_indep : J.IsIndepSet (I : Set W))
    (hI_init : ∀ i j : Fin (Fintype.card W), j < i → ord i ∈ I → ord j ∈ I)
    (hord : J.IsDegeneracyOrdering k ord)
    (hdeg : (((k - 1 : ℕ) : ℝ) / k + α) * Fintype.card V ≤ collectionMinDegree G) :
    ∃ g : W ↪ V,
      IsPatternEmbedding G J χ g ∧
        (∀ x : ↥I, g x.1 = f x) ∧
        (∀ w : W, g w ∉ U \ Finset.univ.image f) := by
  let U' : Finset V := U \ Finset.univ.image f
  have hU'_le : ((U' ∩ Finset.univ).card : ℝ) ≤ α * (Finset.univ : Finset V).card / 4 := by
    have hsub : U' ∩ Finset.univ ⊆ U :=
      Finset.inter_subset_left.trans Finset.sdiff_subset
    have hcard : ((U' ∩ Finset.univ).card : ℝ) ≤ U.card :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    simpa only [Finset.card_univ] using hcard.trans hU
  have hU'_disj : Disjoint U' (Finset.univ.image f) := Finset.sdiff_disjoint
  have hcross : ∀ (i : ι) (v : V),
      (((k - 1 : ℕ) : ℝ) / k + α) * (Finset.univ : Finset V).card ≤
        (G i).crossDegree Finset.univ v := by
    intro i v
    have hcross_eq : (G i).crossDegree Finset.univ v = (G i).degree v := by
      have heq : (G i).crossNeighbors Finset.univ v = (G i).neighborFinset v := by
        ext u
        simp only [mem_crossNeighbors_iff, Finset.mem_univ, true_and, mem_neighborFinset]
      rw [crossDegree_def, heq, card_neighborFinset_eq_degree]
    rw [Finset.card_univ, hcross_eq]
    exact hdeg.trans (Nat.cast_le.mpr (collectionMinDegree_le_degree G i v))
  obtain ⟨g, hg_emb, hg_pin, -, hg_U'⟩ :=
    exists_isPatternEmbedding_of_isDegeneracyOrdering' G Finset.univ J χ I f U' hk
      (by simpa only [Finset.card_univ] using hW) hU'_le hU'_disj hI_indep hI_init hord hcross
  exact ⟨g, hg_emb, hg_pin, hg_U'⟩

/-- Cherry connection lemma: if `(G c₁).crossDegree Z x ≥ (1 / 2 + α / 2) * |Z|` and
`(G c₂).crossDegree Z y ≥ (1 / 2 + α / 2) * |Z|` with `(U ∩ Z).card < α * |Z|` and `x ≠ y`,
there exists a middle vertex `z ∈ Z \ U` forming a colored cherry `![x, z, y]` in colors
`![c₁, c₂]`. -/
lemma exists_cherry_avoiding_of_crossDegree {V ι : Type*} [DecidableEq V]
    (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (Z U : Finset V) {c₁ c₂ : ι} {x y : V} {α : ℝ}
    (hxy : x ≠ y)
    (hdeg₁ : (1 / 2 + α / 2) * Z.card ≤ (G c₁).crossDegree Z x)
    (hdeg₂ : (1 / 2 + α / 2) * Z.card ≤ (G c₂).crossDegree Z y)
    (hU : ((U ∩ Z).card : ℝ) < α * Z.card) :
    ∃ z ∈ Z, z ∉ U ∧ IsPatternPath G ![c₁, c₂] ![x, z, y] := by
  let N₁ : Finset V := (G c₁).crossNeighbors Z x
  let N₂ : Finset V := (G c₂).crossNeighbors Z y
  have hsub : N₁ ∪ N₂ ⊆ Z :=
    Finset.union_subset (fun _ hz ↦ ((G c₁).mem_crossNeighbors_iff Z x _).mp hz |>.1)
      (fun _ hz ↦ ((G c₂).mem_crossNeighbors_iff Z y _).mp hz |>.1)
  have hunion_le : (N₁ ∪ N₂).card ≤ Z.card := Finset.card_le_card hsub
  have hinter_eq : (N₁ ∪ N₂).card + (N₁ ∩ N₂).card = N₁.card + N₂.card :=
    Finset.card_union_add_card_inter N₁ N₂
  have hN₁_card : (N₁.card : ℝ) = (G c₁).crossDegree Z x := by rw [crossDegree_def]
  have hN₂_card : (N₂.card : ℝ) = (G c₂).crossDegree Z y := by rw [crossDegree_def]
  have hinter_ge : α * Z.card ≤ ((N₁ ∩ N₂).card : ℝ) := by
    have hunion_real : ((N₁ ∪ N₂).card : ℝ) ≤ Z.card := Nat.cast_le.mpr hunion_le
    have hinter_real :
        ((N₁ ∪ N₂).card : ℝ) + ((N₁ ∩ N₂).card : ℝ) = (N₁.card : ℝ) + (N₂.card : ℝ) := by
      exact_mod_cast hinter_eq
    linarith
  have hUZ_lt : (((N₁ ∩ N₂) ∩ (U ∩ Z)).card : ℝ) < ((N₁ ∩ N₂).card : ℝ) := by
    have hsub_UZ : (N₁ ∩ N₂) ∩ (U ∩ Z) ⊆ U ∩ Z := Finset.inter_subset_right
    have hle_UZ : (((N₁ ∩ N₂) ∩ (U ∩ Z)).card : ℝ) ≤ ((U ∩ Z).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_UZ)
    linarith
  have hsdiff_pos : 0 < ((N₁ ∩ N₂) \ (U ∩ Z)).card := by
    have hlt_nat : ((N₁ ∩ N₂) ∩ (U ∩ Z)).card < (N₁ ∩ N₂).card := Nat.cast_lt.mp hUZ_lt
    have hsdiff_eq :
        ((N₁ ∩ N₂) \ (U ∩ Z)).card + ((N₁ ∩ N₂) ∩ (U ∩ Z)).card = (N₁ ∩ N₂).card :=
      Finset.card_sdiff_add_card_inter _ _
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
  rcases Finset.mem_sdiff.mp hz with ⟨hz_inter, hz_notUZ⟩
  rcases Finset.mem_inter.mp hz_inter with ⟨hz₁, hz₂⟩
  have hzZ : z ∈ Z := ((G c₁).mem_crossNeighbors_iff Z x z).mp hz₁ |>.1
  have hxz : (G c₁).Adj x z := ((G c₁).mem_crossNeighbors_iff Z x z).mp hz₁ |>.2
  have hyz : (G c₂).Adj y z := ((G c₂).mem_crossNeighbors_iff Z y z).mp hz₂ |>.2
  have hz_notU : z ∉ U := fun h ↦ hz_notUZ (Finset.mem_inter.mpr ⟨h, hzZ⟩)
  exact ⟨z, hzZ, hz_notU, IsPatternPath.cherry hxy hxz hyz.symm⟩

end WholeGraphAndCherry

/-! ### 4. Concrete Sharpness and Positive Witnesses -/

section Witnesses

/-- Complete balanced bipartite graph on `Fin 4` with parts `{0, 1}` and `{2, 3}`, having minimum
degree `2 = ((2 - 1) / 2) * 4` on `4` vertices (`α = 0` boundary for `k = 2`). -/
def bipartiteFinFour : SimpleGraph (Fin 4) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of `bipartiteFinFour`. -/
lemma bipartiteFinFour_def :
    bipartiteFinFour =
      { Adj := fun u v ↦ (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := by
  ext u v; rfl

/-- Characterization of adjacency in `bipartiteFinFour`. -/
@[simp, grind =]
lemma bipartiteFinFour_adj (u v : Fin 4) :
    bipartiteFinFour.Adj u v ↔ (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val) := by
  rfl

/-- Decidable adjacency instance on `bipartiteFinFour`. -/
instance instDecidableRelBipartiteFinFour : DecidableRel bipartiteFinFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (bipartiteFinFour_adj u v)

/-- Every vertex of `bipartiteFinFour` has degree `2 = (2 - 1) / 2 * 4`, attaining the threshold
`((k - 1) / k) * n` with `α = 0` for `k = 2`. -/
lemma degree_bipartiteFinFour (v : Fin 4) : bipartiteFinFour.degree v = 2 := by
  fin_cases v <;> decide

/-- Sharpness witness on `Fin 4` (`k = 2`, `α = 0`): the constant collection of `bipartiteFinFour`
has minimum degree `2 = ((2 - 1) / 2) * 4`, `completeGraph (Fin 3)` ($K_3$) is `2`-degenerate, yet
no pattern embedding of `completeGraph (Fin 3)` into the collection exists because
`bipartiteFinFour` is triangle-free. Thus `0 < α` in
`exists_isPatternEmbedding_of_isDegeneracyOrdering` cannot be relaxed to `0 ≤ α`. -/
theorem not_exists_isPatternEmbedding_completeGraph_three_bipartite_fin_four
    (χ : (completeGraph (Fin 3)).edgeSet → Unit) :
    (completeGraph (Fin 3)).IsDegenerate 2 ∧
      collectionMinDegree (fun _ : Unit ↦ bipartiteFinFour) = 2 ∧
      ¬ ∃ g : Fin 3 ↪ Fin 4,
        IsPatternEmbedding (fun _ : Unit ↦ bipartiteFinFour) (completeGraph (Fin 3)) χ g := by
  refine ⟨?_, ?_, ?_⟩
  · have hdeg3 : (completeGraph (Fin 3)).degeneracy = 2 := by
      simpa [completeGraph] using (degeneracy_top_of_finite (V := Fin 3))
    exact hdeg3 ▸ (completeGraph (Fin 3)).isDegenerate_degeneracy_of_finite
  · apply le_antisymm
    · exact (collectionMinDegree_le_degree (fun _ : Unit ↦ bipartiteFinFour) () 0).trans
        (degree_bipartiteFinFour 0).le
    · rw [le_collectionMinDegree_iff]; intro _; decide
  · rintro ⟨g, hg⟩
    have ha01 := hg.adj (by decide : (completeGraph (Fin 3)).Adj 0 1)
    have ha12 := hg.adj (by decide : (completeGraph (Fin 3)).Adj 1 2)
    have ha02 := hg.adj (by decide : (completeGraph (Fin 3)).Adj 0 2)
    rw [bipartiteFinFour_adj] at ha01 ha12 ha02
    omega

/-- Positive witness on `Fin 28`: applying `exists_isPatternEmbedding_of_collectionMinDegree` with
`k = 2`, `α = 3 / 7`, `J = pathGraph 3`, pinned independent endpoints `I = {0, 2}`, and forbidden
set `U = {2, 3, 4}` yields a pattern embedding into the complete collection on `Fin 28` extending
the pinned endpoints `0 ↦ 0`, `2 ↦ 1` and avoiding `{2, 3, 4}`. -/
theorem exists_isPatternEmbedding_pathGraph_three_fin_twentyEight
    (χ : (pathGraph 3).edgeSet → Fin 2) :
    ∃ g : Fin 3 ↪ Fin 28,
      IsPatternEmbedding (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 28))) (pathGraph 3) χ g ∧
        g 0 = 0 ∧ g 2 = 1 ∧ ∀ w : Fin 3, g w ∉ ({2, 3, 4} : Finset (Fin 28)) := by
  let I : Finset (Fin 3) := {0, 2}
  let f : ↥I ↪ Fin 28 :=
    ⟨fun x ↦ if x.1 = 0 then 0 else 1, by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | simp at hab⟩
  let perm : Fin 3 ≃ Fin 3 :=
    { toFun := ![0, 2, 1], invFun := ![0, 2, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let ord : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := (finCongr (Fintype.card_fin 3)).trans perm
  have hI_indep : (pathGraph 3).IsIndepSet (I : Set (Fin 3)) := by
    intro u hu v hv hne hadj
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact hne rfl | exact absurd hadj (by decide)
  have hI_init : ∀ i j : Fin (Fintype.card (Fin 3)), j < i → ord i ∈ I → ord j ∈ I := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hji hmem
    have hlt : j < i := Fin.mk_lt_mk.mp hji
    have hi3 : i < 3 := by simpa only [Fintype.card_fin] using hi
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · obtain rfl : j = 0 := by omega
      exact (by decide : (0 : Fin 3) ∈ I)
    · exact absurd hmem (by decide : (1 : Fin 3) ∉ I)
  have hord : (pathGraph 3).IsDegeneracyOrdering 2 ord := by
    rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
    intro i
    have hle := (pathGraph 3).card_earlierNeighborFinset_le ord i
    have hi : i.val < 3 := by simpa only [Fintype.card_fin] using i.isLt
    omega
  let U : Finset (Fin 28) := {2, 3, 4}
  have hdeg :
      (((2 - 1 : ℕ) : ℝ) / 2 + 3 / 7) * Fintype.card (Fin 28) ≤
        collectionMinDegree (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 28))) := by
    have hmin : 27 ≤ collectionMinDegree (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 28))) := by
      rw [le_collectionMinDegree_iff]; intro _; rw [minDegree_top, Fintype.card_fin]
    have hmin_real :
        (27 : ℝ) ≤ collectionMinDegree (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 28))) :=
      Nat.cast_le.mpr hmin
    rw [Fintype.card_fin]; linarith
  have hW_bound : (Fintype.card (Fin 3) : ℝ) ≤ (3 / 7 : ℝ) * Fintype.card (Fin 28) / 4 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
  have hU_bound : (U.card : ℝ) ≤ (3 / 7 : ℝ) * Fintype.card (Fin 28) / 4 := by
    have hUreal : (U.card : ℝ) = 3 := by exact_mod_cast (by decide : U.card = 3)
    rw [hUreal]; simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
  obtain ⟨g, hg_emb, hg_pin, hg_avoid⟩ :=
    exists_isPatternEmbedding_of_collectionMinDegree
      (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 28))) (pathGraph 3) χ I f U
      (k := 2) (ord := ord) (α := 3 / 7) (by omega) hW_bound hU_bound
      hI_indep hI_init hord hdeg
  refine ⟨g, hg_emb, hg_pin ⟨0, by decide⟩, hg_pin ⟨2, by decide⟩, fun w hwU ↦ ?_⟩
  have hdisj : Disjoint U (Finset.univ.image f) := by decide
  exact hg_avoid w (Finset.mem_sdiff.mpr ⟨hwU, fun hmem ↦ Finset.disjoint_left.mp hdisj hwU hmem⟩)

end Witnesses

end Papers.arxiv_2310_04138
