module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic.Linarith

/-!
# Monotone Sequence Saturation and the Transitive-Coloring Proof

This module formalizes Section 1.1 and Section 2 of Damásdi, Dong, Scheucher, and Zeng,
*Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), establishing under standard Lean axioms that the
saturation number for monotone subsequences in sequences of distinct real numbers equals the
Erdős–Szekeres Ramsey number `(k - 1) * (l - 1)`.

## Main declarations

- **Monotone subsequence & sequence-saturation API**:
  `Papers.arxiv_2312_01223.HasIncSubseq`, `Papers.arxiv_2312_01223.HasDecSubseq`,
  `Papers.arxiv_2312_01223.IsSeqFree`, `Papers.arxiv_2312_01223.ramSeq`,
  `Papers.arxiv_2312_01223.IsSeqSaturated`, `Papers.arxiv_2312_01223.satSeq`,
  `Papers.arxiv_2312_01223.hasIncSubseq_iff_exists_strictMono`,
  `Papers.arxiv_2312_01223.hasDecSubseq_iff_exists_strictAnti`.
- **Erdős–Szekeres lemma & totalized-value guards**:
  `Papers.arxiv_2312_01223.IsSeqFree.length_le`,
  `Papers.arxiv_2312_01223.bddAbove_setOf_isSeqFree`,
  `Papers.arxiv_2312_01223.exists_isSeqFree_length_eq`,
  `Papers.arxiv_2312_01223.nonempty_setOf_isSeqFree`,
  `Papers.arxiv_2312_01223.ramSeq_eq`,
  `Papers.arxiv_2312_01223.IsSeqFree.isSeqSaturated_of_length_eq`,
  `Papers.arxiv_2312_01223.exists_isSeqSaturated_length_eq`,
  `Papers.arxiv_2312_01223.nonempty_setOf_isSeqSaturated`,
  `Papers.arxiv_2312_01223.satSeq_le_ramSeq`.
- **Transitive colorings, partial colorings & folklore sequence correspondence**:
  `Papers.arxiv_2312_01223.IsTransColoring`, `Papers.arxiv_2312_01223.HasMonoPathEndingAt`,
  `Papers.arxiv_2312_01223.HasMonoPath`, `Papers.arxiv_2312_01223.IsPathFree`,
  `Papers.arxiv_2312_01223.seqColoring`, `Papers.arxiv_2312_01223.isTransColoring_seqColoring`,
  `Papers.arxiv_2312_01223.isSeqFree_iff_isPathFree_seqColoring`,
  `Papers.arxiv_2312_01223.exists_insertIdx_realizing_transColoring`,
  `Papers.arxiv_2312_01223.exists_list_realizing_isTransColoring`,
  `Papers.arxiv_2312_01223.IsPartialTransColoring`,
  `Papers.arxiv_2312_01223.ExtendsPartialColoring`,
  `Papers.arxiv_2312_01223.setEdgeColor`,
  `Papers.arxiv_2312_01223.exists_disjoint_uncolored_of_both_colors_obstructed`,
  `Papers.arxiv_2312_01223.exists_transColoring_extending_of_star_uncolored`.
- **Seidenberg–Moshkovitz–Shapira vertex labeling & sequence saturation**:
  `Papers.arxiv_2312_01223.maxMonoPathLen`, `Papers.arxiv_2312_01223.vertexLabel`,
  `Papers.arxiv_2312_01223.not_vertexLabel_ge_of_lt`,
  `Papers.arxiv_2312_01223.injective_vertexLabel`,
  `Papers.arxiv_2312_01223.isPathFree_iff_forall_vertexLabel_le`,
  `Papers.arxiv_2312_01223.exists_minimal_missing_vertexLabel`,
  `Papers.arxiv_2312_01223.insertVertexIdx`, `Papers.arxiv_2312_01223.forcedPartialColoring`,
  `Papers.arxiv_2312_01223.isPartialTransColoring_forcedPartialColoring`,
  `Papers.arxiv_2312_01223.isPathFree_of_extends_forcedPartialColoring`,
  `Papers.arxiv_2312_01223.satSeq_eq_ramSeq`, `Papers.arxiv_2312_01223.satSeq_eq`,
  `Papers.arxiv_2312_01223.isSeqSaturated_two_one_four_three_and_satSeq_three_three`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.01223`):

- `\label{sec:intro}` (Section 1.1, lines 76–91): `HasIncSubseq`, `HasDecSubseq`, `IsSeqFree`,
  `ramSeq`, `IsSeqSaturated`, `satSeq`.
- `\label{eq:ESL}`: `ramSeq_eq`.
- `\label{thm:sat_s}`: `satSeq_eq_ramSeq`, `satSeq_eq`.
- `\label{sec:warmup}` (Section 2, lines 157–402) & `\label{obs:ord}`: `vertexLabel`,
  `not_vertexLabel_ge_of_lt`, `injective_vertexLabel`, `forcedPartialColoring`,
  `isPartialTransColoring_forcedPartialColoring`,
  `exists_disjoint_uncolored_of_both_colors_obstructed`,
  `isPathFree_of_extends_forcedPartialColoring`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_01223

section SequenceDefs

/-- A sequence `s : List ℝ` has a strictly increasing subsequence of length `k` if it contains a
sublist `t` of length `k` chained by `(<)`. -/
def HasIncSubseq (s : List ℝ) (k : ℕ) : Prop :=
  ∃ t : List ℝ, t.Sublist s ∧ t.length = k ∧ t.IsChain (· < ·)

lemma hasIncSubseq_def (s : List ℝ) (k : ℕ) :
    HasIncSubseq s k = ∃ t : List ℝ, t.Sublist s ∧ t.length = k ∧ t.IsChain (· < ·) := by rfl

@[simp, grind =]
lemma hasIncSubseq_iff {s : List ℝ} {k : ℕ} :
    HasIncSubseq s k ↔ ∃ t : List ℝ, t.Sublist s ∧ t.length = k ∧ t.IsChain (· < ·) := by rfl

/-- A sequence `s : List ℝ` has a strictly decreasing subsequence of length `l` if it contains a
sublist `t` of length `l` chained by `(>)`. -/
def HasDecSubseq (s : List ℝ) (l : ℕ) : Prop :=
  ∃ t : List ℝ, t.Sublist s ∧ t.length = l ∧ t.IsChain (· > ·)

lemma hasDecSubseq_def (s : List ℝ) (l : ℕ) :
    HasDecSubseq s l = ∃ t : List ℝ, t.Sublist s ∧ t.length = l ∧ t.IsChain (· > ·) := by rfl

@[simp, grind =]
lemma hasDecSubseq_iff {s : List ℝ} {l : ℕ} :
    HasDecSubseq s l ↔ ∃ t : List ℝ, t.Sublist s ∧ t.length = l ∧ t.IsChain (· > ·) := by rfl

/-- A sequence `s : List ℝ` is `(k, l)`-sequence-free if its entries are pairwise distinct and it
contains neither a strictly increasing subsequence of length `k` nor a strictly decreasing
subsequence of length `l`. -/
def IsSeqFree (s : List ℝ) (k l : ℕ) : Prop :=
  s.Nodup ∧ ¬ HasIncSubseq s k ∧ ¬ HasDecSubseq s l

lemma isSeqFree_def (s : List ℝ) (k l : ℕ) :
    IsSeqFree s k l = (s.Nodup ∧ ¬ HasIncSubseq s k ∧ ¬ HasDecSubseq s l) := by rfl

@[simp, grind =]
lemma isSeqFree_iff {s : List ℝ} {k l : ℕ} :
    IsSeqFree s k l ↔ s.Nodup ∧ ¬ HasIncSubseq s k ∧ ¬ HasDecSubseq s l := by rfl

/-- The Erdős–Szekeres Ramsey number `ramSeq k l` for monotone subsequences, defined as the
supremum of lengths of `(k, l)`-sequence-free lists of real numbers. -/
noncomputable def ramSeq (k l : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqFree s k l}

lemma ramSeq_def (k l : ℕ) :
    ramSeq k l = sSup {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqFree s k l} := by rfl

/-- A sequence `s : List ℝ` is `(k, l)`-sequence-saturated if it is `(k, l)`-sequence-free and
inserting any new real number `x ∉ s` at any position `i ≤ s.length` destroys `(k, l)`-sequence
freeness. -/
def IsSeqSaturated (s : List ℝ) (k l : ℕ) : Prop :=
  IsSeqFree s k l ∧ ∀ (x : ℝ), x ∉ s → ∀ (i : ℕ), i ≤ s.length → ¬ IsSeqFree (s.insertIdx i x) k l

lemma isSeqSaturated_def (s : List ℝ) (k l : ℕ) :
    IsSeqSaturated s k l =
      (IsSeqFree s k l ∧
        ∀ (x : ℝ), x ∉ s → ∀ (i : ℕ), i ≤ s.length → ¬ IsSeqFree (s.insertIdx i x) k l) := by
  rfl

@[simp, grind =]
lemma isSeqSaturated_iff {s : List ℝ} {k l : ℕ} :
    IsSeqSaturated s k l ↔
      IsSeqFree s k l ∧
        ∀ (x : ℝ), x ∉ s → ∀ (i : ℕ), i ≤ s.length → ¬ IsSeqFree (s.insertIdx i x) k l := by
  rfl

/-- The saturation number `satSeq k l` for monotone subsequences, defined as the infimum of lengths
of `(k, l)`-sequence-saturated lists of real numbers. -/
noncomputable def satSeq (k l : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqSaturated s k l}

lemma satSeq_def (k l : ℕ) :
    satSeq k l = sInf {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqSaturated s k l} := by rfl

private lemma exists_sublist_isChain_iff_exists_orderEmb {s : List ℝ} {k : ℕ}
    {r : ℝ → ℝ → Prop} [IsTrans ℝ r] :
    (∃ t : List ℝ, t.Sublist s ∧ t.length = k ∧ t.IsChain r) ↔
      ∃ f : Fin k ↪o Fin s.length, ∀ ⦃i j : Fin k⦄, i < j → r s[f i] s[f j] := by
  constructor
  · rintro ⟨t, hsub, hlen, hchain⟩
    obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    rw [List.isChain_iff_pairwise, List.pairwise_iff_get] at hchain
    let e : Fin k ≃o Fin t.length := Fin.castOrderIso hlen.symm
    refine ⟨e.toOrderEmbedding.trans g, fun i j hij ↦ ?_⟩
    have hgi := hg (e i); have hgj := hg (e j)
    simp only [List.get_eq_getElem] at hgi hgj hchain
    change r s[(g (e i)).val] s[(g (e j)).val]
    rw [← hgi, ← hgj]
    exact hchain (e i) (e j) (e.strictMono hij)
  · rintro ⟨f, hf⟩
    refine ⟨List.ofFn (fun i : Fin k ↦ s[f i]), ?_, List.length_ofFn, ?_⟩
    · rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      let e : Fin (List.ofFn (fun i : Fin k ↦ s[f i])).length ≃o Fin k :=
        Fin.castOrderIso List.length_ofFn
      refine ⟨e.toOrderEmbedding.trans f, fun ix ↦ ?_⟩
      change (List.ofFn (fun i : Fin k ↦ s[f i]))[ix.val] = s[(f (e ix)).val]
      exact List.getElem_ofFn _
    · rw [List.isChain_ofFn]
      exact fun i _ ↦ hf (Nat.lt_succ_self i)

/-- A sequence `s : List ℝ` has a strictly increasing subsequence of length `k` if and only if
there exists an order embedding `f : Fin k ↪o Fin s.length` along which `i ↦ s[f i]` is strictly
monotone. -/
theorem hasIncSubseq_iff_exists_strictMono {s : List ℝ} {k : ℕ} :
    HasIncSubseq s k ↔ ∃ f : Fin k ↪o Fin s.length, StrictMono (fun i ↦ s[f i]) :=
  exists_sublist_isChain_iff_exists_orderEmb

/-- A sequence `s : List ℝ` has a strictly decreasing subsequence of length `l` if and only if
there exists an order embedding `f : Fin l ↪o Fin s.length` along which `i ↦ s[f i]` is strictly
antitone. -/
theorem hasDecSubseq_iff_exists_strictAnti {s : List ℝ} {l : ℕ} :
    HasDecSubseq s l ↔ ∃ f : Fin l ↪o Fin s.length, StrictAnti (fun i ↦ s[f i]) := by
  have : IsTrans ℝ (· > ·) := ⟨fun _ _ _ hxy hyz ↦ lt_trans hyz hxy⟩
  exact exists_sublist_isChain_iff_exists_orderEmb

end SequenceDefs

section ErdosSzekeresRamsey

/-- Any `(k, l)`-sequence-free list of real numbers has length at most `(k - 1) * (l - 1)`. -/
theorem IsSeqFree.length_le {s : List ℝ} {k l : ℕ} (hs : IsSeqFree s k l) :
    s.length ≤ (k - 1) * (l - 1) := by
  by_contra hlt
  have hle : (k - 1) * (l - 1) + 1 ≤ s.length := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have hinj : Function.Injective (fun i : Fin s.length ↦ s[i]) := fun i j hij ↦
    (hs.1.get_inj_iff).mp hij
  rcases exists_strictMono_or_strictAnti_of_injective_of_le hle hinj with ⟨g, hg⟩ | ⟨h, hh⟩
  · exact hs.2.1 (hasIncSubseq_iff_exists_strictMono.mpr ⟨g, hg⟩)
  · exact hs.2.2 (hasDecSubseq_iff_exists_strictAnti.mpr ⟨h, hh⟩)

/-- The set of lengths of `(k, l)`-sequence-free lists of real numbers is bounded above. -/
theorem bddAbove_setOf_isSeqFree (k l : ℕ) :
    BddAbove {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqFree s k l} :=
  ⟨(k - 1) * (l - 1), fun _ ⟨_, hlen, hs⟩ ↦ hlen ▸ hs.length_le⟩

private def blockReversalReal (a b : ℕ) (p : Fin a ×ₗ (Fin b)ᵒᵈ) : ℝ :=
  (((ofLex p).1.val : ℤ) * ((b : ℤ) + 1) - ((OrderDual.ofDual (ofLex p).2).val : ℤ) : ℤ)

private lemma strictMono_blockReversalReal (a b : ℕ) :
    StrictMono (blockReversalReal a b) := by
  intro p q hpq
  rw [Prod.Lex.lt_iff] at hpq
  unfold blockReversalReal
  exact_mod_cast (by
    have hjb : ((OrderDual.ofDual (ofLex q).2).val : ℤ) < (b : ℤ) :=
      Int.ofNat_lt.mpr (OrderDual.ofDual (ofLex q).2).isLt
    have hj0 : (0 : ℤ) ≤ ((OrderDual.ofDual (ofLex p).2).val : ℤ) := Int.natCast_nonneg _
    rcases hpq with h1 | ⟨h1, h2⟩
    · have hi : ((ofLex p).1.val : ℤ) + 1 ≤ ((ofLex q).1.val : ℤ) :=
        Int.ofNat_le.mpr (Nat.succ_le_of_lt h1)
      nlinarith
    · rw [h1]
      have hj : ((OrderDual.ofDual (ofLex q).2).val : ℤ) <
          ((OrderDual.ofDual (ofLex p).2).val : ℤ) := Int.ofNat_lt.mpr h2
      linarith :
    (((ofLex p).1.val : ℤ) * ((b : ℤ) + 1) - ((OrderDual.ofDual (ofLex p).2).val : ℤ)) <
      (((ofLex q).1.val : ℤ) * ((b : ℤ) + 1) - ((OrderDual.ofDual (ofLex q).2).val : ℤ)))

/-- For all `1 ≤ k` and `1 ≤ l`, there exists a `(k, l)`-sequence-free list of real numbers of
exact length `(k - 1) * (l - 1)`. -/
theorem exists_isSeqFree_length_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ s : List ℝ, s.length = (k - 1) * (l - 1) ∧ IsSeqFree s k l := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hl
  let φ := blockReversalReal a b
  have hφ : StrictMono φ := strictMono_blockReversalReal a b
  let f : Fin (a * b) → ℝ := φ ∘ erdosSzekeresExtremalSeq a b
  let e : Fin (List.ofFn f).length ≃o Fin (a * b) := Fin.castOrderIso List.length_ofFn
  refine ⟨List.ofFn f, List.length_ofFn,
    List.nodup_ofFn.mpr (hφ.injective.comp (injective_erdosSzekeresExtremalSeq a b)), ?_, ?_⟩
  · rw [hasIncSubseq_iff_exists_strictMono]
    rintro ⟨g, hg⟩
    refine not_exists_monotone_erdosSzekeresExtremalSeq a b ⟨g.trans e.toOrderEmbedding, ?_⟩
    intro u v huv
    have h1 : (List.ofFn f)[g u] = f ((g.trans e.toOrderEmbedding) u) := List.getElem_ofFn _
    have h2 : (List.ofFn f)[g v] = f ((g.trans e.toOrderEmbedding) v) := List.getElem_ofFn _
    have hle : f ((g.trans e.toOrderEmbedding) u) ≤ f ((g.trans e.toOrderEmbedding) v) := by
      rw [← h1, ← h2]; exact hg.monotone huv
    exact hφ.le_iff_le.mp hle
  · rw [hasDecSubseq_iff_exists_strictAnti]
    rintro ⟨g, hg⟩
    refine not_exists_antitone_erdosSzekeresExtremalSeq a b ⟨g.trans e.toOrderEmbedding, ?_⟩
    intro u v huv
    have h1 : (List.ofFn f)[g u] = f ((g.trans e.toOrderEmbedding) u) := List.getElem_ofFn _
    have h2 : (List.ofFn f)[g v] = f ((g.trans e.toOrderEmbedding) v) := List.getElem_ofFn _
    have hle : f ((g.trans e.toOrderEmbedding) v) ≤ f ((g.trans e.toOrderEmbedding) u) := by
      rw [← h2, ← h1]; exact hg.antitone huv
    exact hφ.le_iff_le.mp hle

/-- For all `1 ≤ k` and `1 ≤ l`, the set of lengths of `(k, l)`-sequence-free lists of real numbers
is nonempty. -/
theorem nonempty_setOf_isSeqFree {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqFree s k l}.Nonempty :=
  let ⟨s, hlen, hs⟩ := exists_isSeqFree_length_eq hk hl
  ⟨(k - 1) * (l - 1), s, hlen, hs⟩

/-- **Erdős–Szekeres lemma**: for all `1 ≤ k` and `1 ≤ l`, the maximum length `ramSeq k l` of a
`(k, l)`-sequence-free list of distinct real numbers equals `(k - 1) * (l - 1)`. -/
theorem ramSeq_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ramSeq k l = (k - 1) * (l - 1) := by
  rw [ramSeq_def]
  exact le_antisymm
    (csSup_le (nonempty_setOf_isSeqFree hk hl) fun _ ⟨_, hlen, hs⟩ ↦ hlen ▸ hs.length_le)
    (le_csSup (bddAbove_setOf_isSeqFree k l) (exists_isSeqFree_length_eq hk hl))

/-- Every `(k, l)`-sequence-free list `s` achieving the maximum length `(k - 1) * (l - 1)` is
`(k, l)`-sequence-saturated. -/
theorem IsSeqFree.isSeqSaturated_of_length_eq {s : List ℝ} {k l : ℕ}
    (hs : IsSeqFree s k l) (hlen : s.length = (k - 1) * (l - 1)) :
    IsSeqSaturated s k l := by
  refine ⟨hs, fun x _ i hi hins ↦ ?_⟩
  have hle := hins.length_le
  rw [List.length_insertIdx_of_le_length hi, hlen] at hle
  omega

/-- For all `1 ≤ k` and `1 ≤ l`, there exists a `(k, l)`-sequence-saturated list of real numbers
of length `(k - 1) * (l - 1)`. -/
theorem exists_isSeqSaturated_length_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ s : List ℝ, s.length = (k - 1) * (l - 1) ∧ IsSeqSaturated s k l :=
  let ⟨s, hlen, hs⟩ := exists_isSeqFree_length_eq hk hl
  ⟨s, hlen, hs.isSeqSaturated_of_length_eq hlen⟩

/-- For all `1 ≤ k` and `1 ≤ l`, the set of lengths of `(k, l)`-sequence-saturated lists of real
numbers is nonempty. -/
theorem nonempty_setOf_isSeqSaturated {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {n : ℕ | ∃ s : List ℝ, s.length = n ∧ IsSeqSaturated s k l}.Nonempty :=
  let ⟨s, hlen, hs⟩ := exists_isSeqSaturated_length_eq hk hl
  ⟨(k - 1) * (l - 1), s, hlen, hs⟩

/-- For all `1 ≤ k` and `1 ≤ l`, the monotone sequence saturation number is at most the
corresponding Ramsey number: `satSeq k l ≤ ramSeq k l`. -/
theorem satSeq_le_ramSeq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satSeq k l ≤ ramSeq k l := by
  rw [satSeq_def, ramSeq_eq hk hl]
  exact Nat.sInf_le (exists_isSeqSaturated_length_eq hk hl)

end ErdosSzekeresRamsey

section TransitiveColorings

/-- A 2-coloring `c : Fin N → Fin N → Bool` on ordered pairs `i < j` is transitive if whenever
`i < j < m` and both `(i, j)` and `(j, m)` receive color `b`, `(i, m)` also receives color `b`. -/
def IsTransColoring {N : ℕ} (c : Fin N → Fin N → Bool) : Prop :=
  ∀ ⦃i j m : Fin N⦄ {b : Bool}, i < j → j < m → c i j = b → c j m = b → c i m = b

lemma isTransColoring_def {N : ℕ} (c : Fin N → Fin N → Bool) :
    IsTransColoring c =
      ∀ ⦃i j m : Fin N⦄ {b : Bool}, i < j → j < m → c i j = b → c j m = b → c i m = b := by rfl

@[simp, grind =]
lemma isTransColoring_iff {N : ℕ} {c : Fin N → Fin N → Bool} :
    IsTransColoring c ↔
      ∀ ⦃i j m : Fin N⦄ {b : Bool}, i < j → j < m → c i j = b → c j m = b → c i m = b := by rfl

/-- A 2-coloring `c` on `Fin N` has a monochromatic monotone path of color `b` and edge-length `p`
ending at `v` if there is an order embedding `f : Fin (p + 1) ↪o Fin N` with `f (Fin.last p) = v`
whose consecutive edges all have color `b`. -/
def HasMonoPathEndingAt {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (v : Fin N) (p : ℕ) : Prop :=
  ∃ f : Fin (p + 1) ↪o Fin N, f (Fin.last p) = v ∧ ∀ a : Fin p, c (f a.castSucc) (f a.succ) = b

lemma hasMonoPathEndingAt_def {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (v : Fin N) (p : ℕ) :
    HasMonoPathEndingAt c b v p =
      ∃ f : Fin (p + 1) ↪o Fin N,
        f (Fin.last p) = v ∧ ∀ a : Fin p, c (f a.castSucc) (f a.succ) = b := by rfl

@[simp, grind =]
lemma hasMonoPathEndingAt_iff {N : ℕ} {c : Fin N → Fin N → Bool} {b : Bool} {v : Fin N} {p : ℕ} :
    HasMonoPathEndingAt c b v p ↔
      ∃ f : Fin (p + 1) ↪o Fin N,
        f (Fin.last p) = v ∧ ∀ a : Fin p, c (f a.castSucc) (f a.succ) = b := by rfl

/-- A 2-coloring `c` on `Fin N` contains a monochromatic monotone path of color `b` and edge-length
`p` (`p + 1` vertices). -/
def HasMonoPath {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (p : ℕ) : Prop :=
  ∃ f : Fin (p + 1) ↪o Fin N, ∀ a : Fin p, c (f a.castSucc) (f a.succ) = b

lemma hasMonoPath_def {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (p : ℕ) :
    HasMonoPath c b p =
      ∃ f : Fin (p + 1) ↪o Fin N, ∀ a : Fin p, c (f a.castSucc) (f a.succ) = b := by rfl

@[simp, grind =]
lemma hasMonoPath_iff {N : ℕ} {c : Fin N → Fin N → Bool} {b : Bool} {p : ℕ} :
    HasMonoPath c b p ↔
      ∃ f : Fin (p + 1) ↪o Fin N, ∀ a : Fin p, c (f a.castSucc) (f a.succ) = b := by rfl

/-- A 2-coloring `c` on `Fin N` is `(kr, lb)`-path-free if it has neither a `true` (red) monotone
path of edge-length `kr` nor a `false` (blue) monotone path of edge-length `lb`. -/
def IsPathFree {N : ℕ} (c : Fin N → Fin N → Bool) (kr lb : ℕ) : Prop :=
  ¬ HasMonoPath c true kr ∧ ¬ HasMonoPath c false lb

lemma isPathFree_def {N : ℕ} (c : Fin N → Fin N → Bool) (kr lb : ℕ) :
    IsPathFree c kr lb = (¬ HasMonoPath c true kr ∧ ¬ HasMonoPath c false lb) := by rfl

@[simp, grind =]
lemma isPathFree_iff {N : ℕ} {c : Fin N → Fin N → Bool} {kr lb : ℕ} :
    IsPathFree c kr lb ↔ ¬ HasMonoPath c true kr ∧ ¬ HasMonoPath c false lb := by rfl

/-- The edge 2-coloring on `Fin s.length` induced by `s : List ℝ`, coloring `(i, j)` by `true`
(red) when `s[i] < s[j]` and `false` (blue) otherwise. -/
noncomputable def seqColoring (s : List ℝ) (i j : Fin s.length) : Bool :=
  decide (s[i] < s[j])

lemma seqColoring_def (s : List ℝ) (i j : Fin s.length) :
    seqColoring s i j = decide (s[i] < s[j]) := by rfl

@[simp, grind =]
lemma seqColoring_eq_true_iff {s : List ℝ} {i j : Fin s.length} :
    seqColoring s i j = true ↔ s[i] < s[j] := by
  rw [seqColoring_def, decide_eq_true_iff]

lemma seqColoring_eq_false_iff_of_nodup {s : List ℝ} (hs : s.Nodup) {i j : Fin s.length}
    (hij : i ≠ j) :
    seqColoring s i j = false ↔ s[j] < s[i] := by
  rw [seqColoring_def, decide_eq_false_iff_not, not_lt]
  have hne : s[i] ≠ s[j] := fun heq ↦ hij ((hs.get_inj_iff).mp heq)
  exact ⟨fun hle ↦ lt_of_le_of_ne hle hne.symm, le_of_lt⟩

/-- For any list `s : List ℝ` of distinct real numbers, `seqColoring s` is a transitive
2-coloring. -/
theorem isTransColoring_seqColoring {s : List ℝ} (hs : s.Nodup) :
    IsTransColoring (seqColoring s) := by
  intro i j m b hij hjm h1 h2
  cases b
  · rw [seqColoring_eq_false_iff_of_nodup hs hij.ne] at h1
    rw [seqColoring_eq_false_iff_of_nodup hs hjm.ne] at h2
    rw [seqColoring_eq_false_iff_of_nodup hs (hij.trans hjm).ne]
    exact lt_trans h2 h1
  · simp only [seqColoring_eq_true_iff] at h1 h2 ⊢
    exact lt_trans h1 h2

/-- A sequence `s : List ℝ` has a strictly increasing `(kr + 1)`-subsequence if and only if
`seqColoring s` contains a `true`-monotone path of edge-length `kr`. -/
theorem hasIncSubseq_succ_iff_hasMonoPath_seqColoring {s : List ℝ} {kr : ℕ} :
    HasIncSubseq s (kr + 1) ↔ HasMonoPath (seqColoring s) true kr := by
  rw [hasIncSubseq_iff_exists_strictMono, hasMonoPath_iff]
  exact exists_congr fun _ ↦ by simp only [Fin.strictMono_iff_lt_succ, seqColoring_eq_true_iff]

/-- A nodup sequence `s : List ℝ` has a strictly decreasing `(lb + 1)`-subsequence if and only if
`seqColoring s` contains a `false`-monotone path of edge-length `lb`. -/
theorem hasDecSubseq_succ_iff_hasMonoPath_seqColoring {s : List ℝ} (hs : s.Nodup) {lb : ℕ} :
    HasDecSubseq s (lb + 1) ↔ HasMonoPath (seqColoring s) false lb := by
  rw [hasDecSubseq_iff_exists_strictAnti, hasMonoPath_iff]
  refine exists_congr fun f ↦ ?_
  rw [show StrictAnti (fun i ↦ s[f i]) ↔ StrictMono (fun i ↦ OrderDual.toDual s[f i]) from Iff.rfl,
    Fin.strictMono_iff_lt_succ]
  exact forall_congr' fun a ↦
    (seqColoring_eq_false_iff_of_nodup hs (f.strictMono Fin.castSucc_lt_succ).ne).symm

/-- For any nodup list `s : List ℝ` and `kr, lb : ℕ`, `s` is `(kr + 1, lb + 1)`-sequence-free if
and only if `seqColoring s` is `(kr, lb)`-path-free. -/
theorem isSeqFree_iff_isPathFree_seqColoring {s : List ℝ} (hs : s.Nodup) {kr lb : ℕ} :
    IsSeqFree s (kr + 1) (lb + 1) ↔ IsPathFree (seqColoring s) kr lb := by
  simp only [isSeqFree_iff, hs, true_and, isPathFree_iff,
    hasIncSubseq_succ_iff_hasMonoPath_seqColoring,
    hasDecSubseq_succ_iff_hasMonoPath_seqColoring hs]

private lemma getElem_insertIdx_succAbove (s : List ℝ) (x : ℝ) (idx : Fin (s.length + 1))
    (u : Fin s.length) :
    (s.insertIdx idx.val x)[(idx.succAbove u).val]'(by
      rw [List.length_insertIdx_of_le_length (Nat.le_of_lt_succ idx.isLt)]
      exact (idx.succAbove u).isLt) = s[u] := by
  by_cases hlt : u.val < idx.val
  · have hsu : (idx.succAbove u).val = u.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt), Fin.val_castSucc]
    simp only [hsu]
    exact List.getElem_insertIdx_of_lt hlt _
  · have hge : idx.val ≤ u.val := Nat.le_of_not_lt hlt
    have hsu : (idx.succAbove u).val = u.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge), Fin.val_succ]
    simp only [hsu]
    exact List.getElem_insertIdx_of_gt (Nat.lt_succ_of_le hge) _

private lemma cPlus_of_relWithIdx {M : ℕ} {c : Fin M → Fin M → Bool} (hc : IsTransColoring c)
    (idx y₁ y₂ : Fin M) (hy₁ : y₁ ≠ idx) (hy₂ : y₂ ≠ idx) (hy₁₂ : y₁ < y₂) (b : Bool)
    (h1 : (if y₁ < idx then c y₁ idx else !c idx y₁) = b)
    (h2 : (if y₂ < idx then c y₂ idx else !c idx y₂) = !b) :
    c y₁ y₂ = b := by
  have hopp_of_ne : ∀ {z : Bool}, z ≠ b → z = !b := by
    intro z hz; cases z <;> cases b <;>
      simp_all only [ne_eq, not_true_eq_false, Bool.not_true, Bool.not_false]
  by_cases hlt1 : y₁ < idx <;> by_cases hlt2 : y₂ < idx
  · rw [ite_eq_left hlt1] at h1; rw [ite_eq_left hlt2] at h2
    by_contra hne
    have := hc hy₁₂ hlt2 (hopp_of_ne hne) h2
    rw [h1] at this; cases b <;> exact Bool.noConfusion this
  · rw [ite_eq_left hlt1] at h1; rw [ite_eq_right hlt2] at h2
    have hgt2 : idx < y₂ := lt_of_le_of_ne (le_of_not_gt hlt2) hy₂.symm
    exact hc hlt1 hgt2 h1 (Bool.not_inj h2)
  · exact absurd (hy₁₂.trans hlt2) hlt1
  · rw [ite_eq_right hlt1] at h1; rw [ite_eq_right hlt2] at h2
    have hgt1 : idx < y₁ := lt_of_le_of_ne (le_of_not_gt hlt1) hy₁.symm
    have hc1 : c idx y₁ = !b := by
      cases b <;> cases hci : c idx y₁ <;> simp_all only [Bool.not_true, Bool.not_false]
    have hc2 : c idx y₂ = b := Bool.not_inj h2
    by_contra hne
    have := hc hgt1 hy₁₂ hc1 (hopp_of_ne hne)
    rw [hc2] at this; cases b <;> exact Bool.noConfusion this

/-- **Folklore one-vertex realization**: if `s : List ℝ` has distinct entries and `cPlus` is a
transitive 2-coloring on `Fin (s.length + 1)` extending `seqColoring s` along `idx.succAbove`, then
there exists `x : ℝ` (`x ∉ s`) such that `s.insertIdx idx.val x` is nodup and its induced coloring
`seqColoring` agrees with `cPlus` on all ordered pairs. -/
theorem exists_insertIdx_realizing_transColoring {s : List ℝ} (hs : s.Nodup)
    (idx : Fin (s.length + 1)) (cPlus : Fin (s.length + 1) → Fin (s.length + 1) → Bool)
    (htrans : IsTransColoring cPlus)
    (hext : ∀ ⦃u v : Fin s.length⦄, u < v →
      cPlus (idx.succAbove u) (idx.succAbove v) = seqColoring s u v) :
    ∃ x : ℝ, x ∉ s ∧ (s.insertIdx idx.val x).Nodup ∧
      ∀ (hlen : (s.insertIdx idx.val x).length = s.length + 1)
        ⦃y₁ y₂ : Fin (s.insertIdx idx.val x).length⦄, y₁ < y₂ →
        seqColoring (s.insertIdx idx.val x) y₁ y₂ = cPlus (y₁.cast hlen) (y₂.cast hlen) := by
  let isLower (u : Fin s.length) : Bool :=
    if idx.succAbove u < idx then cPlus (idx.succAbove u) idx else !cPlus idx (idx.succAbove u)
  have hsep : ∀ u v : Fin s.length, isLower u = true → isLower v = false → s[u] < s[v] := by
    intro u v hu hv
    have huv_ne : u ≠ v := by rintro rfl; rw [hu] at hv; exact Bool.noConfusion hv
    rcases lt_or_gt_of_ne huv_ne with huv | hvu
    · rw [← seqColoring_eq_true_iff, ← hext huv]
      exact cPlus_of_relWithIdx htrans idx _ _ (idx.succAbove_ne u) (idx.succAbove_ne v)
        (idx.strictMono_succAbove huv) true hu hv
    · rw [← seqColoring_eq_false_iff_of_nodup hs hvu.ne, ← hext hvu]
      exact cPlus_of_relWithIdx htrans idx _ _ (idx.succAbove_ne v) (idx.succAbove_ne u)
        (idx.strictMono_succAbove hvu) false hv hu
  let Lset : Finset ℝ :=
    ((Finset.univ : Finset (Fin s.length)).filter fun u ↦ isLower u = true).image fun u ↦ s[u]
  let Uset : Finset ℝ :=
    ((Finset.univ : Finset (Fin s.length)).filter fun u ↦ isLower u = false).image fun u ↦ s[u]
  have hLU : ∀ a ∈ Lset, ∀ b ∈ Uset, a < b := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hsep u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  obtain ⟨x, hxL, hxU⟩ : ∃ x : ℝ, (∀ a ∈ Lset, a < x) ∧ (∀ b ∈ Uset, x < b) := by
    by_cases hL : Lset.Nonempty <;> by_cases hU : Uset.Nonempty
    · have hgap := hLU _ (Finset.max'_mem Lset hL) _ (Finset.min'_mem Uset hU)
      exact ⟨(Lset.max' hL + Uset.min' hU) / 2,
        fun a ha ↦ by linarith [Finset.le_max' Lset a ha],
        fun b hb ↦ by linarith [Finset.min'_le Uset b hb]⟩
    · exact ⟨Lset.max' hL + 1, fun a ha ↦ by linarith [Finset.le_max' Lset a ha],
        fun b hb ↦ False.elim (hU ⟨b, hb⟩)⟩
    · exact ⟨Uset.min' hU - 1, fun a ha ↦ False.elim (hL ⟨a, ha⟩),
        fun b hb ↦ by linarith [Finset.min'_le Uset b hb]⟩
    · exact ⟨0, fun a ha ↦ False.elim (hL ⟨a, ha⟩), fun b hb ↦ False.elim (hU ⟨b, hb⟩)⟩
  have hxu_lt : ∀ u, isLower u = true → s[u] < x := fun u hu ↦
    hxL s[u] (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
  have hxu_gt : ∀ u, isLower u = false → x < s[u] := fun u hu ↦
    hxU s[u] (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
  have hx_not_mem : x ∉ s := by
    intro hmem
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hmem
    cases hlu : isLower u
    · exact (hxu_gt u hlu).ne rfl
    · exact (hxu_lt u hlu).ne' rfl
  have hlen0 : (s.insertIdx idx.val x).length = s.length + 1 :=
    List.length_insertIdx_of_le_length (a := x) (Nat.le_of_lt_succ idx.isLt)
  have hget_idx : ∀ {y : Fin (s.insertIdx idx.val x).length},
      y.cast hlen0 = idx → (s.insertIdx idx.val x)[y] = x := by
    intro y hy
    have hval : y.val = idx.val := congrArg Fin.val hy
    have hlt_len : idx.val < (s.insertIdx idx.val x).length := by
      rw [hlen0]; exact idx.isLt
    have hself : (s.insertIdx idx.val x)[idx.val]'hlt_len = x :=
      List.getElem_insertIdx_self hlt_len
    simpa only [Fin.getElem_fin, hval] using hself
  have hget_succ : ∀ {y : Fin (s.insertIdx idx.val x).length} {u : Fin s.length},
      y.cast hlen0 = idx.succAbove u → (s.insertIdx idx.val x)[y] = s[u] := by
    intro y u hy
    have hval : y.val = (idx.succAbove u).val := congrArg Fin.val hy
    simp only [Fin.getElem_fin, hval]
    exact getElem_insertIdx_succAbove s x idx u
  have hnodup' : (s.insertIdx idx.val x).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro yi yj hij
    suffices yi.cast hlen0 = yj.cast hlen0 from Fin.ext (by simpa using congrArg Fin.val this)
    rcases Fin.eq_self_or_eq_succAbove idx (yi.cast hlen0) with hyi | ⟨u, hyi⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove idx (yj.cast hlen0) with hyj | ⟨v, hyj⟩
    · exact hyi.trans hyj.symm
    · exfalso
      have hij' : x = s[v] := (hget_idx hyi).symm.trans (hij.trans (hget_succ hyj))
      exact hx_not_mem (hij' ▸ List.getElem_mem _)
    · exfalso
      have hij' : s[u] = x := (hget_succ hyi).symm.trans (hij.trans (hget_idx hyj))
      exact hx_not_mem (hij'.symm ▸ List.getElem_mem _)
    · have hij' : s[u] = s[v] := (hget_succ hyi).symm.trans (hij.trans (hget_succ hyj))
      have huv : u = v := (hs.get_inj_iff).mp hij'
      rw [hyi, hyj, huv]
  refine ⟨x, hx_not_mem, hnodup', fun hlen y₁ y₂ hy₁₂ ↦ ?_⟩
  have hlen_irrel : hlen = hlen0 := Subsingleton.elim _ _
  subst hlen_irrel
  rcases Fin.eq_self_or_eq_succAbove idx (y₁.cast hlen) with hz₁ | ⟨u, hz₁⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove idx (y₂.cast hlen) with hz₂ | ⟨v, hz₂⟩
  · have hy_eq : y₁ = y₂ := Fin.ext (by simpa using congrArg Fin.val (hz₁.trans hz₂.symm))
    exact absurd hy_eq hy₁₂.ne
  · have hidx_lt : idx < idx.succAbove v := by
      have : y₁.cast hlen < y₂.cast hlen := hy₁₂
      rwa [hz₁, hz₂] at this
    rw [seqColoring_def, hget_idx hz₁, hget_succ hz₂, hz₁, hz₂]
    have hlow : isLower v = !cPlus idx (idx.succAbove v) :=
      ite_eq_right (not_lt_of_gt hidx_lt)
    cases hc : cPlus idx (idx.succAbove v) <;> simp only [hc] at hlow
    · exact decide_eq_false (not_lt_of_gt (hxu_lt v hlow))
    · exact decide_eq_true (hxu_gt v hlow)
  · have hu_lt : idx.succAbove u < idx := by
      have : y₁.cast hlen < y₂.cast hlen := hy₁₂
      rwa [hz₁, hz₂] at this
    rw [seqColoring_def, hget_succ hz₁, hget_idx hz₂, hz₁, hz₂]
    have hlow : isLower u = cPlus (idx.succAbove u) idx := ite_eq_left hu_lt
    cases hc : cPlus (idx.succAbove u) idx <;> simp only [hc] at hlow
    · exact decide_eq_false (not_lt_of_gt (hxu_gt u hlow))
    · exact decide_eq_true (hxu_lt u hlow)
  · have huv : u < v := idx.strictMono_succAbove.lt_iff_lt.mp (by
      have : y₁.cast hlen < y₂.cast hlen := hy₁₂
      rwa [hz₁, hz₂] at this)
    rw [seqColoring_def, hget_succ hz₁, hget_succ hz₂, hz₁, hz₂, hext huv, seqColoring_def]

/-- **Folklore correspondence**: every transitive 2-coloring `c` on `Fin N` is realized by a list
`s : List ℝ` of `N` distinct real numbers via `seqColoring s`. -/
theorem exists_list_realizing_isTransColoring {N : ℕ} {c : Fin N → Fin N → Bool}
    (hc : IsTransColoring c) :
    ∃ (s : List ℝ) (hlen : s.length = N), s.Nodup ∧
      ∀ ⦃i j : Fin s.length⦄, i < j → seqColoring s i j = c (i.cast hlen) (j.cast hlen) := by
  induction N with
  | zero => exact ⟨[], rfl, List.nodup_nil, fun i _ _ ↦ Fin.elim0 i⟩
  | succ N ih =>
    let c₀ : Fin N → Fin N → Bool := fun u v ↦ c u.castSucc v.castSucc
    have hc₀ : IsTransColoring c₀ := fun u v w b huv hvw h1 h2 ↦
      hc (Fin.castSucc_lt_castSucc_iff.mpr huv) (Fin.castSucc_lt_castSucc_iff.mpr hvw) h1 h2
    obtain ⟨s, hlen, hs, hs_eq⟩ := ih hc₀
    subst hlen
    let idx : Fin (s.length + 1) := Fin.last s.length
    have hsucc : ∀ u : Fin s.length, idx.succAbove u = u.castSucc := congrFun Fin.succAbove_last
    obtain ⟨x, _, hnodup', hcol⟩ := exists_insertIdx_realizing_transColoring hs idx c hc
      (fun u v huv ↦ by rw [hsucc u, hsucc v, hs_eq huv]; rfl)
    have hlen' : (s.insertIdx idx.val x).length = s.length + 1 :=
      List.length_insertIdx_of_le_length (a := x) (Nat.le_refl s.length)
    exact ⟨s.insertIdx idx.val x, hlen', hnodup', hcol hlen'⟩

end TransitiveColorings

section IndependentPairObstruction

/-- A partial 2-coloring `pc : Fin M → Fin M → Option Bool` on ordered pairs `x < y` is free of
non-transitive triples if whenever `x < y < z` have `pc x y = some b` and `pc y z = some b`, the
pair `(x, z)` is not colored with the opposite color `some (!b)`. -/
def IsPartialTransColoring {M : ℕ} (pc : Fin M → Fin M → Option Bool) : Prop :=
  ∀ ⦃x y z : Fin M⦄ {b : Bool},
    x < y → y < z → pc x y = some b → pc y z = some b → pc x z ≠ some (!b)

lemma isPartialTransColoring_def {M : ℕ} (pc : Fin M → Fin M → Option Bool) :
    IsPartialTransColoring pc =
      ∀ ⦃x y z : Fin M⦄ {b : Bool},
        x < y → y < z → pc x y = some b → pc y z = some b → pc x z ≠ some (!b) := by rfl

@[simp, grind =]
lemma isPartialTransColoring_iff {M : ℕ} {pc : Fin M → Fin M → Option Bool} :
    IsPartialTransColoring pc ↔
      ∀ ⦃x y z : Fin M⦄ {b : Bool},
        x < y → y < z → pc x y = some b → pc y z = some b → pc x z ≠ some (!b) := by rfl

/-- A total 2-coloring `c : Fin M → Fin M → Bool` extends a partial coloring `pc` if `c` agrees
with every already-colored ordered pair `x < y` of `pc`. -/
def ExtendsPartialColoring {M : ℕ} (pc : Fin M → Fin M → Option Bool)
    (c : Fin M → Fin M → Bool) : Prop :=
  ∀ ⦃x y : Fin M⦄ {b : Bool}, x < y → pc x y = some b → c x y = b

lemma extendsPartialColoring_def {M : ℕ} (pc : Fin M → Fin M → Option Bool)
    (c : Fin M → Fin M → Bool) :
    ExtendsPartialColoring pc c =
      ∀ ⦃x y : Fin M⦄ {b : Bool}, x < y → pc x y = some b → c x y = b := by rfl

@[simp, grind =]
lemma extendsPartialColoring_iff {M : ℕ} {pc : Fin M → Fin M → Option Bool}
    {c : Fin M → Fin M → Bool} :
    ExtendsPartialColoring pc c ↔
      ∀ ⦃x y : Fin M⦄ {b : Bool}, x < y → pc x y = some b → c x y = b := by rfl

/-- Update a partial coloring `pc` on the single ordered pair `(A, C)` to color `some b`. -/
def setEdgeColor {M : ℕ} (pc : Fin M → Fin M → Option Bool) (A C : Fin M) (b : Bool)
    (x y : Fin M) : Option Bool :=
  if x = A ∧ y = C then some b else pc x y

lemma setEdgeColor_def {M : ℕ} (pc : Fin M → Fin M → Option Bool) (A C : Fin M) (b : Bool)
    (x y : Fin M) :
    setEdgeColor pc A C b x y = if x = A ∧ y = C then some b else pc x y := by rfl

@[simp, grind =]
lemma setEdgeColor_self {M : ℕ} (pc : Fin M → Fin M → Option Bool) (A C : Fin M) (b : Bool) :
    setEdgeColor pc A C b A C = some b := by
  simp [setEdgeColor_def]

private def IsColorObstruction {M : ℕ} (pc : Fin M → Fin M → Option Bool)
    (A C : Fin M) (b : Bool) (B : Fin M) : Prop :=
  (B < A ∧ pc B A = some (!b) ∧ pc B C = some b) ∨
    (A < B ∧ B < C ∧ pc A B = some b ∧ pc B C = some b) ∨
    (C < B ∧ pc C B = some (!b) ∧ pc A B = some b)

private lemma exists_obstruction_of_not_isPartialTransColoring {M : ℕ}
    {pc : Fin M → Fin M → Option Bool} (hpc : IsPartialTransColoring pc) {A C : Fin M}
    (hAC : A < C) {b : Bool} (hnot : ¬ IsPartialTransColoring (setEdgeColor pc A C (!b))) :
    ∃ B : Fin M, IsColorObstruction pc A C b B := by
  rw [isPartialTransColoring_iff] at hnot
  push Not at hnot
  obtain ⟨x, y, z, d, hxy, hyz, h1, h2, h3⟩ := hnot
  rw [setEdgeColor_def] at h1 h2 h3
  by_cases hx1 : x = A ∧ y = C
  · rcases hx1 with ⟨hxA, hyC⟩; subst x y
    rw [ite_eq_left ⟨rfl, rfl⟩] at h1
    rw [ite_eq_right (fun h ↦ hAC.ne h.1.symm)] at h2
    rw [ite_eq_right (fun h ↦ hyz.ne h.2.symm)] at h3
    injection h1 with hd; subst hd
    simp only [Bool.not_not] at h3
    exact ⟨z, Or.inr (Or.inr ⟨hyz, h2, h3⟩)⟩
  · rw [ite_eq_right hx1] at h1
    by_cases hx2 : y = A ∧ z = C
    · rcases hx2 with ⟨hyA, hzC⟩; subst y z
      rw [ite_eq_left ⟨rfl, rfl⟩] at h2
      rw [ite_eq_right (fun h ↦ hxy.ne h.1)] at h3
      injection h2 with hd; subst hd
      simp only [Bool.not_not] at h3
      exact ⟨x, Or.inl ⟨hxy, h1, h3⟩⟩
    · rw [ite_eq_right hx2] at h2
      by_cases hx3 : x = A ∧ z = C
      · rcases hx3 with ⟨hxA, hzC⟩; subst x z
        rw [ite_eq_left ⟨rfl, rfl⟩] at h3
        have hd : d = b := by injection h3 with h3'; exact Bool.not_inj h3'.symm
        subst hd
        exact ⟨y, Or.inr (Or.inl ⟨hxy, hyz, h1, h2⟩)⟩
      · rw [ite_eq_right hx3] at h3
        exact False.elim (hpc hxy hyz h1 h2 h3)

private lemma uncolored_of_obstruction_lt {M : ℕ} {pc : Fin M → Fin M → Option Bool}
    (hpc : IsPartialTransColoring pc) {A C B₁ B₂ : Fin M} (hAC : A < C) {b : Bool}
    (h1 : IsColorObstruction pc A C b B₁) (h2 : IsColorObstruction pc A C (!b) B₂)
    (hB : B₁ < B₂) :
    B₁ ≠ A ∧ B₁ ≠ C ∧ B₂ ≠ A ∧ B₂ ≠ C ∧ pc B₁ B₂ = none := by
  have hdisj_one : ∀ {X : Fin M} {d : Bool}, IsColorObstruction pc A C d X → X ≠ A ∧ X ≠ C := by
    rintro X d (⟨hlt, -⟩ | ⟨hgt, hlt, -⟩ | ⟨hgt, -⟩)
    · exact ⟨hlt.ne, (hlt.trans hAC).ne⟩
    · exact ⟨hgt.ne', hlt.ne⟩
    · exact ⟨(hAC.trans hgt).ne', hgt.ne'⟩
  obtain ⟨n1, n2⟩ := hdisj_one h1
  obtain ⟨n3, n4⟩ := hdisj_one h2
  refine ⟨n1, n2, n3, n4, ?_⟩
  cases hcol : pc B₁ B₂ with
  | none => rfl
  | some d =>
    exfalso
    have hd_or : d = b ∨ d = !b := by cases b <;> cases d <;> decide
    unfold IsColorObstruction at h1 h2
    simp only [Bool.not_not] at h2
    rcases h1 with ⟨hB₁A, pB₁A, pB₁C⟩ | ⟨hAB₁, hB₁C, pAB₁, pB₁C⟩ | ⟨hCB₁, pCB₁, pAB₁⟩ <;>
      rcases h2 with ⟨hB₂A, pB₂A, pB₂C⟩ | ⟨hAB₂, hB₂C, pAB₂, pB₂C⟩ | ⟨hCB₂, pCB₂, pAB₂⟩
    · rcases hd_or with rfl | rfl
      · exact hpc hB hB₂A hcol pB₂A pB₁A
      · exact hpc hB (hB₂A.trans hAC) hcol pB₂C (by simpa using pB₁C)
    · rcases hd_or with rfl | rfl
      · exact hpc hB₁A hAB₂ pB₁A pAB₂ (by simpa using hcol)
      · exact hpc hB hB₂C hcol pB₂C (by simpa using pB₁C)
    · rcases hd_or with rfl | rfl
      · exact hpc hB₁A (hAC.trans hCB₂) pB₁A pAB₂ (by simpa using hcol)
      · exact hpc (hB₁A.trans hAC) hCB₂ pB₁C pCB₂ hcol
    · exact absurd (hB.trans hB₂A) (not_lt_of_gt hAB₁)
    · rcases hd_or with rfl | rfl
      · exact hpc hAB₁ hB pAB₁ hcol pAB₂
      · exact hpc hB hB₂C hcol pB₂C (by simpa using pB₁C)
    · rcases hd_or with rfl | rfl
      · exact hpc hAB₁ hB pAB₁ hcol pAB₂
      · exact hpc hB₁C hCB₂ pB₁C pCB₂ hcol
    · exact absurd (hB.trans hB₂A) (not_lt_of_gt (hAC.trans hCB₁))
    · exact absurd (hB.trans hB₂C) (not_lt_of_gt hCB₁)
    · rcases hd_or with rfl | rfl
      · exact hpc (hAC.trans hCB₁) hB pAB₁ hcol pAB₂
      · exact hpc hCB₁ hB pCB₁ hcol (by simpa using pCB₂)

/-- **Independent-Pair Obstruction Lemma**: in any partial 2-coloring `pc` on `Fin M` without
non-transitive triples, if an uncolored ordered pair `(A, C)` (`A < C`) can neither be colored
`true` nor `false` without creating a non-transitive triple, then there exists another uncolored
ordered pair `(U, V)` (`U < V`) vertex-disjoint from `{A, C}`. -/
theorem exists_disjoint_uncolored_of_both_colors_obstructed {M : ℕ}
    {pc : Fin M → Fin M → Option Bool} (hpc : IsPartialTransColoring pc) {A C : Fin M}
    (hAC : A < C) (htrue : ¬ IsPartialTransColoring (setEdgeColor pc A C true))
    (hfalse : ¬ IsPartialTransColoring (setEdgeColor pc A C false)) :
    ∃ U V : Fin M, U < V ∧ pc U V = none ∧ Disjoint ({A, C} : Finset (Fin M)) {U, V} := by
  obtain ⟨B₁, hB₁⟩ := exists_obstruction_of_not_isPartialTransColoring hpc hAC (b := true) hfalse
  obtain ⟨B₂, hB₂⟩ := exists_obstruction_of_not_isPartialTransColoring hpc hAC (b := false) htrue
  have hne : B₁ ≠ B₂ := by
    rintro rfl
    rcases hB₁ with ⟨h1, -, p1⟩ | ⟨h1, h1', p1, -⟩ | ⟨h1, -, p1⟩ <;>
      rcases hB₂ with ⟨h2, -, p2⟩ | ⟨h2, h2', p2, -⟩ | ⟨h2, -, p2⟩
    · rw [p1] at p2; exact Option.some_injective _ p2 |> Bool.noConfusion
    · exact lt_asymm h1 h2
    · exact lt_asymm h1 (hAC.trans h2)
    · exact lt_asymm h1 h2
    · rw [p1] at p2; exact Option.some_injective _ p2 |> Bool.noConfusion
    · exact lt_asymm h1' h2
    · exact lt_asymm h2 (hAC.trans h1)
    · exact lt_asymm h2' h1
    · rw [p1] at p2; exact Option.some_injective _ p2 |> Bool.noConfusion
  have hfinish : ∀ {U V : Fin M} {b : Bool}, IsColorObstruction pc A C b U →
      IsColorObstruction pc A C (!b) V → U < V →
      ∃ U' V' : Fin M, U' < V' ∧ pc U' V' = none ∧ Disjoint ({A, C} : Finset (Fin M)) {U', V'} := by
    intro U V b hU hV hlt
    obtain ⟨n1, n2, n3, n4, hnone⟩ := uncolored_of_obstruction_lt hpc hAC hU hV hlt
    refine ⟨U, V, hlt, hnone, Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> contradiction
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hfinish hB₁ hB₂ hlt
  · exact hfinish hB₂ hB₁ hgt

/-- If a partial coloring `pc` on `Fin M` has no non-transitive triples and all of its uncolored
ordered pairs `x < y` are incident to a single vertex `v₀`, then `pc` admits a total transitive
2-coloring extension `c`. -/
theorem exists_transColoring_extending_of_star_uncolored {M : ℕ}
    {pc : Fin M → Fin M → Option Bool} (hpc : IsPartialTransColoring pc) (v₀ : Fin M)
    (hstar : ∀ ⦃x y : Fin M⦄, x < y → pc x y = none → x = v₀ ∨ y = v₀) :
    ∃ c : Fin M → Fin M → Bool, IsTransColoring c ∧ ExtendsPartialColoring pc c := by
  let uncolored (q : Fin M → Fin M → Option Bool) : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ q p.1 p.2 = none
  suffices ∀ (n : ℕ) (q : Fin M → Fin M → Option Bool),
      (uncolored q).card = n → IsPartialTransColoring q →
      (∀ ⦃x y : Fin M⦄, x < y → q x y = none → x = v₀ ∨ y = v₀) →
      ∃ c : Fin M → Fin M → Bool, IsTransColoring c ∧ ExtendsPartialColoring q c from
    this (uncolored pc).card pc rfl hpc hstar
  intro n
  induction n with
  | zero =>
    intro q hcard hq _
    have hall : ∀ ⦃x y : Fin M⦄, x < y → ∃ b : Bool, q x y = some b := by
      intro x y hxy
      rw [← Option.ne_none_iff_exists']
      intro hnone
      have hmem : (x, y) ∈ uncolored q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hnone⟩
      exact Finset.card_eq_zero.mp hcard ▸ hmem |> Finset.notMem_empty _
    refine ⟨fun x y ↦ (q x y).getD false, ?_, fun x y b _ hqxy ↦ by simp [hqxy]⟩
    intro x y z b hxy hyz h1 h2
    dsimp only at h1 h2 ⊢
    obtain ⟨b₁, hb₁⟩ := hall hxy
    obtain ⟨b₂, hb₂⟩ := hall hyz
    obtain ⟨b₃, hb₃⟩ := hall (hxy.trans hyz)
    rw [hb₁, Option.getD_some] at h1
    rw [hb₂, Option.getD_some] at h2
    subst h1 h2
    have hne := hq hxy hyz hb₁ hb₂
    rw [hb₃] at hne ⊢
    cases b₂ <;> cases b₃ <;>
      simp_all only [Option.getD_some, Option.some.injEq, Bool.not_true, Bool.not_false,
        ne_eq, not_true_eq_false]
  | succ m ih =>
    intro q hcard hq hqstar
    have hpos : 0 < (uncolored q).card := by omega
    obtain ⟨⟨A, C⟩, hmem⟩ := Finset.card_pos.mp hpos
    obtain ⟨hAC, hnone⟩ := (Finset.mem_filter.mp hmem).2
    have hor : IsPartialTransColoring (setEdgeColor q A C true) ∨
        IsPartialTransColoring (setEdgeColor q A C false) := by
      by_contra hboth; push Not at hboth
      obtain ⟨U, V, hUV, hUV_none, hdisj⟩ :=
        exists_disjoint_uncolored_of_both_colors_obstructed hq hAC hboth.1 hboth.2
      have hvAC : v₀ ∈ ({A, C} : Finset (Fin M)) := by
        rcases hqstar hAC hnone with rfl | rfl <;> simp
      have hvUV : v₀ ∈ ({U, V} : Finset (Fin M)) := by
        rcases hqstar hUV hUV_none with rfl | rfl <;> simp
      exact Finset.disjoint_left.mp hdisj hvAC hvUV
    obtain ⟨b, hb⟩ : ∃ b : Bool, IsPartialTransColoring (setEdgeColor q A C b) :=
      hor.elim (⟨true, ·⟩) (⟨false, ·⟩)
    let q' := setEdgeColor q A C b
    have huncol_eq : uncolored q' = (uncolored q).erase (A, C) := by
      ext ⟨x, y⟩
      simp only [uncolored, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        q', setEdgeColor_def]
      by_cases hxy_eq : x = A ∧ y = C <;> simp [hxy_eq]
    have hcard' : (uncolored q').card = m := by
      rw [huncol_eq, Finset.card_erase_of_mem hmem, hcard, Nat.add_sub_cancel]
    have hq'star : ∀ ⦃x y : Fin M⦄, x < y → q' x y = none → x = v₀ ∨ y = v₀ := by
      intro x y hxy hq'none
      dsimp only [q'] at hq'none
      rw [setEdgeColor_def] at hq'none
      split_ifs at hq'none
      exact hqstar hxy hq'none
    obtain ⟨c, hc, hext'⟩ := ih q' hcard' hb hq'star
    refine ⟨c, hc, fun x y d hxy hqxy ↦ hext' hxy ?_⟩
    dsimp only [q']
    rw [setEdgeColor_def, ite_eq_right]
    · exact hqxy
    · rintro ⟨rfl, rfl⟩; rw [hnone] at hqxy; exact absurd hqxy (by simp)

end IndependentPairObstruction

section VertexLabelingSaturation

private lemma val_le_of_orderEmb {q N : ℕ} (f : Fin q ↪o Fin N) : ∀ a : Fin q, a.val ≤ (f a).val
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨m + 1, hm⟩ =>
    Nat.succ_le_of_lt <| lt_of_le_of_lt (val_le_of_orderEmb f ⟨m, Nat.lt_of_succ_lt hm⟩)
      (f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m)))

private lemma hasMonoPathEndingAt_zero {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (v : Fin N) :
    HasMonoPathEndingAt c b v 0 :=
  ⟨OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ v)
    (fun i j hij ↦ by have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega),
    rfl, fun a ↦ Fin.elim0 a⟩

private lemma le_val_of_hasMonoPathEndingAt {N : ℕ} {c : Fin N → Fin N → Bool} {b : Bool}
    {v : Fin N} {p : ℕ} (h : HasMonoPathEndingAt c b v p) : p ≤ v.val := by
  obtain ⟨f, hfv, -⟩ := h
  simpa only [Fin.val_last, hfv] using val_le_of_orderEmb f (Fin.last p)

/-- Maximum edge-length of a monochromatic monotone `b`-path ending at `v : Fin N` in `c`. -/
noncomputable def maxMonoPathLen {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (v : Fin N) : ℕ :=
  sSup {p : ℕ | HasMonoPathEndingAt c b v p}

lemma maxMonoPathLen_def {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool) (v : Fin N) :
    maxMonoPathLen c b v = sSup {p : ℕ | HasMonoPathEndingAt c b v p} := by rfl

private lemma bddAbove_hasMonoPathEndingAt {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool)
    (v : Fin N) : BddAbove {p : ℕ | HasMonoPathEndingAt c b v p} :=
  ⟨v.val, fun _ hp ↦ le_val_of_hasMonoPathEndingAt hp⟩

private lemma hasMonoPathEndingAt_maxMonoPathLen {N : ℕ} (c : Fin N → Fin N → Bool) (b : Bool)
    (v : Fin N) : HasMonoPathEndingAt c b v (maxMonoPathLen c b v) :=
  Nat.sSup_mem ⟨0, hasMonoPathEndingAt_zero c b v⟩ (bddAbove_hasMonoPathEndingAt c b v)

private lemma le_maxMonoPathLen {N : ℕ} {c : Fin N → Fin N → Bool} {b : Bool} {v : Fin N} {p : ℕ}
    (hp : HasMonoPathEndingAt c b v p) : p ≤ maxMonoPathLen c b v :=
  le_csSup (bddAbove_hasMonoPathEndingAt c b v) hp

/-- The Seidenberg–Moshkovitz–Shapira vertex label `L(v) = (1 + ℓ_r, 1 + ℓ_b)` of `v : Fin N` under
a 2-coloring `c`. -/
noncomputable def vertexLabel {N : ℕ} (c : Fin N → Fin N → Bool) (v : Fin N) : ℕ × ℕ :=
  (1 + maxMonoPathLen c true v, 1 + maxMonoPathLen c false v)

lemma vertexLabel_def {N : ℕ} (c : Fin N → Fin N → Bool) (v : Fin N) :
    vertexLabel c v = (1 + maxMonoPathLen c true v, 1 + maxMonoPathLen c false v) := by rfl

private def labelCoord : Bool → ℕ × ℕ → ℕ
  | true, L => L.1
  | false, L => L.2

private lemma maxMonoPathLen_succ_le_of_edge {N : ℕ} {c : Fin N → Fin N → Bool} {b : Bool}
    {u v : Fin N} (huv : u < v) (hcol : c u v = b) :
    maxMonoPathLen c b u + 1 ≤ maxMonoPathLen c b v := by
  let p := maxMonoPathLen c b u
  obtain ⟨f, hfu, hfcol⟩ : HasMonoPathEndingAt c b u p := hasMonoPathEndingAt_maxMonoPathLen c b u
  let g : Fin (p + 2) → Fin N := Fin.lastCases v f
  have hg_mono : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro a
    refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
    · change (Fin.lastCases v f (Fin.last p).castSucc : Fin N) <
        Fin.lastCases v f (Fin.last p).succ
      rw [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last, hfu]
      exact huv
    · change (Fin.lastCases v f a₀.castSucc.castSucc : Fin N) <
        Fin.lastCases v f a₀.castSucc.succ
      rw [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.lastCases_castSucc]
      exact f.strictMono Fin.castSucc_lt_succ
  apply le_maxMonoPathLen
  refine ⟨OrderEmbedding.ofStrictMono g hg_mono, ?_, fun a ↦ Fin.lastCases ?_ (fun a₀ ↦ ?_) a⟩
  · change Fin.lastCases v f (Fin.last (p + 1)) = v
    exact Fin.lastCases_last
  · change c (Fin.lastCases v f (Fin.last p).castSucc) (Fin.lastCases v f (Fin.last p).succ) = b
    rw [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last, hfu, hcol]
  · change c (Fin.lastCases v f a₀.castSucc.castSucc) (Fin.lastCases v f a₀.castSucc.succ) = b
    rw [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.lastCases_castSucc]
    exact hfcol a₀

private lemma labelCoord_vertexLabel_lt_of_edge {N : ℕ} {c : Fin N → Fin N → Bool} {u v : Fin N}
    {b : Bool} (huv : u < v) (hcol : c u v = b) :
    labelCoord b (vertexLabel c u) < labelCoord b (vertexLabel c v) := by
  have h := maxMonoPathLen_succ_le_of_edge huv hcol
  cases b <;> (simp only [labelCoord, vertexLabel_def]; omega)

/-- Strict order monotonicity of vertex labels: if `u < v`, then `vertexLabel c v` is strictly
larger than `vertexLabel c u` in at least one coordinate, so
`¬ (vertexLabel c v ≤ vertexLabel c u)`. -/
theorem not_vertexLabel_ge_of_lt {N : ℕ} {c : Fin N → Fin N → Bool} {u v : Fin N} (huv : u < v) :
    ¬ (vertexLabel c v ≤ vertexLabel c u) := by
  intro hle
  cases hcol : c u v
  · exact (labelCoord_vertexLabel_lt_of_edge huv hcol).not_ge hle.2
  · exact (labelCoord_vertexLabel_lt_of_edge huv hcol).not_ge hle.1

/-- Distinct vertices receive distinct vertex labels under any 2-coloring `c`. -/
theorem injective_vertexLabel {N : ℕ} (c : Fin N → Fin N → Bool) :
    Function.Injective (vertexLabel c) := by
  intro u v huv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_vertexLabel_ge_of_lt hlt huv.symm.le
  · exact not_vertexLabel_ge_of_lt hgt huv.le

/-- A 2-coloring `c` on `Fin N` is `(kr, lb)`-path-free if and only if every vertex label is
componentwise at most `(kr, lb)`. -/
theorem isPathFree_iff_forall_vertexLabel_le {N : ℕ} {c : Fin N → Fin N → Bool} {kr lb : ℕ} :
    IsPathFree c kr lb ↔ ∀ v : Fin N, (vertexLabel c v).1 ≤ kr ∧ (vertexLabel c v).2 ≤ lb := by
  have hcoord : ∀ b m, ¬ HasMonoPath c b m ↔ ∀ v : Fin N, 1 + maxMonoPathLen c b v ≤ m := by
    intro b m; constructor
    · intro hno v; by_contra hgt
      have hm_le : m ≤ maxMonoPathLen c b v := by omega
      obtain ⟨f, -, hfcol⟩ := hasMonoPathEndingAt_maxMonoPathLen c b v
      exact hno ⟨(Fin.castLEOrderEmb (Nat.succ_le_succ hm_le)).trans f,
        fun a ↦ hfcol (Fin.castLE hm_le a)⟩
    · rintro hall ⟨f, hfcol⟩
      have hle := le_maxMonoPathLen ⟨f, rfl, hfcol⟩
      have hbound := hall (f (Fin.last m))
      omega
  rw [isPathFree_iff, hcoord true kr, hcoord false lb, ← forall_and]; rfl

/-- Insertion position `v⁺` in `Fin (N + 1)` for a target missing label `L₀`, placed immediately
after the last vertex `w` with `vertexLabel c w ≤ L₀`, or at `0` if none exists. -/
noncomputable def insertVertexIdx {N : ℕ} (c : Fin N → Fin N → Bool) (L₀ : ℕ × ℕ) : Fin (N + 1) :=
  let S := (Finset.univ : Finset (Fin N)).filter fun u ↦ vertexLabel c u ≤ L₀
  if h : S.Nonempty then (S.max' h).succ else 0

lemma insertVertexIdx_def {N : ℕ} (c : Fin N → Fin N → Bool) (L₀ : ℕ × ℕ) :
    insertVertexIdx c L₀ =
      let S := (Finset.univ : Finset (Fin N)).filter fun u ↦ vertexLabel c u ≤ L₀
      if h : S.Nonempty then (S.max' h).succ else 0 := by rfl

private def uninsertIdx {N : ℕ} (idx x : Fin (N + 1)) (hx : x ≠ idx) : Fin N :=
  if hlt : x.val < idx.val then
    ⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ idx.isLt)⟩
  else
    ⟨x.val - 1, by
      have : idx.val < x.val :=
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hx (Fin.ext h.symm))
      omega⟩

private lemma succAbove_uninsertIdx {N : ℕ} (idx x : Fin (N + 1)) (hx : x ≠ idx) :
    idx.succAbove (uninsertIdx idx x hx) = x := by
  apply Fin.ext
  by_cases hlt : x.val < idx.val
  · have hu : uninsertIdx idx x hx = ⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ idx.isLt)⟩ :=
      dite_eq_left hlt
    rw [hu, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; exact hlt),
      Fin.val_castSucc]
  · have hgt : idx.val < x.val :=
      lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hx (Fin.ext h.symm))
    have hu_val : (uninsertIdx idx x hx).val = x.val - 1 := by
      unfold uninsertIdx; rw [dite_eq_right hlt]
    have hle : idx ≤ (uninsertIdx idx x hx).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, hu_val]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, hu_val]
    omega

private lemma uninsertIdx_succAbove {N : ℕ} (idx : Fin (N + 1)) (u : Fin N) :
    uninsertIdx idx (idx.succAbove u) (idx.succAbove_ne u) = u :=
  idx.succAbove_right_injective (succAbove_uninsertIdx idx (idx.succAbove u) (idx.succAbove_ne u))

private lemma uninsertIdx_lt_uninsertIdx {N : ℕ} {idx x y : Fin (N + 1)} (hx : x ≠ idx)
    (hy : y ≠ idx) (hxy : x < y) :
    uninsertIdx idx x hx < uninsertIdx idx y hy :=
  idx.strictMono_succAbove.lt_iff_lt.mp (by
    rw [succAbove_uninsertIdx, succAbove_uninsertIdx]; exact hxy)

private noncomputable def targetVertexLabel {N : ℕ} (c : Fin N → Fin N → Bool) (L₀ : ℕ × ℕ)
    (z : Fin (N + 1)) : ℕ × ℕ :=
  if hz : z = insertVertexIdx c L₀ then L₀
  else vertexLabel c (uninsertIdx (insertVertexIdx c L₀) z hz)

/-- Forced partial 2-coloring on `Fin (N + 1)` obtained by inserting `v⁺ = insertVertexIdx c L₀`
with intended label `L₀`, preserving `c` on original vertices, coloring edges incident to `v⁺` when
forced by a single coordinate increase, and leaving edges where both coordinates strictly increase
uncolored (`none`). -/
noncomputable def forcedPartialColoring {N : ℕ} (c : Fin N → Fin N → Bool) (L₀ : ℕ × ℕ)
    (x y : Fin (N + 1)) : Option Bool :=
  if h : x ≠ insertVertexIdx c L₀ ∧ y ≠ insertVertexIdx c L₀ then
    some (c (uninsertIdx (insertVertexIdx c L₀) x h.1) (uninsertIdx (insertVertexIdx c L₀) y h.2))
  else if (targetVertexLabel c L₀ x).1 < (targetVertexLabel c L₀ y).1 ∧
      (targetVertexLabel c L₀ x).2 < (targetVertexLabel c L₀ y).2 then
    none
  else if (targetVertexLabel c L₀ x).1 < (targetVertexLabel c L₀ y).1 then
    some true
  else
    some false

private lemma not_targetVertexLabel_ge_of_lt {N : ℕ} {c : Fin N → Fin N → Bool} {L₀ : ℕ × ℕ}
    (hmiss : ∀ u : Fin N, vertexLabel c u ≠ L₀) {x y : Fin (N + 1)} (hxy : x < y) :
    ¬ (targetVertexLabel c L₀ y ≤ targetVertexLabel c L₀ x) := by
  let idx := insertVertexIdx c L₀
  let S := (Finset.univ : Finset (Fin N)).filter fun u ↦ vertexLabel c u ≤ L₀
  by_cases hx : x = idx
  · have hy : y ≠ idx := (hx ▸ hxy).ne'
    let v := uninsertIdx idx y hy
    have hidx_lt : idx < idx.succAbove v := by rw [succAbove_uninsertIdx]; exact hx ▸ hxy
    rw [show targetVertexLabel c L₀ x = L₀ from dite_eq_left hx,
      show targetVertexLabel c L₀ y = vertexLabel c v from dite_eq_right hy]
    intro hv_le
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_le⟩
    have hSne : S.Nonempty := ⟨v, hvS⟩
    have hidx_eq : idx = (S.max' hSne).succ := by
      dsimp only [idx]; rw [insertVertexIdx_def]; exact dite_eq_left hSne
    have hv_max : v.val ≤ (S.max' hSne).val := Finset.le_max' S v hvS
    have hlt_max : v.castSucc < (S.max' hSne).succ := by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    have hsu : idx.succAbove v = v.castSucc := by
      rw [hidx_eq]; exact Fin.succAbove_of_castSucc_lt _ _ hlt_max
    rw [hsu, hidx_eq] at hidx_lt
    exact lt_asymm hidx_lt hlt_max
  · by_cases hy : y = idx
    · let u := uninsertIdx idx x hx
      have hu_lt : idx.succAbove u < idx := by rw [succAbove_uninsertIdx]; exact hy ▸ hxy
      rw [show targetVertexLabel c L₀ x = vertexLabel c u from dite_eq_right hx,
        show targetVertexLabel c L₀ y = L₀ from dite_eq_left hy]
      have hSne : S.Nonempty := by
        by_contra hSemp
        have hidx0 : idx = 0 := by
          dsimp only [idx]; rw [insertVertexIdx_def]; exact dite_eq_right hSemp
        rw [hidx0] at hu_lt; exact Nat.not_lt_zero _ hu_lt
      have hidx_eq : idx = (S.max' hSne).succ := by
        dsimp only [idx]; rw [insertVertexIdx_def]; exact dite_eq_left hSne
      let w := S.max' hSne
      have hw_le : vertexLabel c w ≤ L₀ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hu_le_w : u ≤ w := by
        by_contra hgt
        have hlt_w : w.val < u.val := lt_of_not_ge hgt
        have hge_idx : idx ≤ u.castSucc := by
          rw [hidx_eq, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge_idx, hidx_eq, Fin.lt_def, Fin.val_succ,
          Fin.val_succ] at hu_lt
        omega
      intro hL₀_le
      rcases eq_or_lt_of_le hu_le_w with huw | hu_lt_w
      · rw [huw] at hL₀_le; exact hmiss w (le_antisymm hw_le hL₀_le)
      · exact not_vertexLabel_ge_of_lt hu_lt_w (hw_le.trans hL₀_le)
    · rw [show targetVertexLabel c L₀ x = vertexLabel c (uninsertIdx idx x hx) from
          dite_eq_right hx,
        show targetVertexLabel c L₀ y = vertexLabel c (uninsertIdx idx y hy) from
          dite_eq_right hy]
      exact not_vertexLabel_ge_of_lt (uninsertIdx_lt_uninsertIdx hx hy hxy)

private lemma forcedPartialColoring_eq_some {N : ℕ} {c : Fin N → Fin N → Bool} {L₀ : ℕ × ℕ}
    (hmiss : ∀ u : Fin N, vertexLabel c u ≠ L₀) {x y : Fin (N + 1)} {b : Bool} (hxy : x < y)
    (hcol : forcedPartialColoring c L₀ x y = some b) :
    labelCoord b (targetVertexLabel c L₀ x) < labelCoord b (targetVertexLabel c L₀ y) ∧
      (¬ (x ≠ insertVertexIdx c L₀ ∧ y ≠ insertVertexIdx c L₀) →
        labelCoord (!b) (targetVertexLabel c L₀ y) ≤
          labelCoord (!b) (targetVertexLabel c L₀ x)) := by
  have hnot_ge := not_targetVertexLabel_ge_of_lt hmiss hxy
  unfold forcedPartialColoring at hcol
  split_ifs at hcol with hboth h1 h2
  · injection hcol with hc; subst hc
    rw [show targetVertexLabel c L₀ x = vertexLabel c (uninsertIdx _ x hboth.1) from
        dite_eq_right hboth.1,
      show targetVertexLabel c L₀ y = vertexLabel c (uninsertIdx _ y hboth.2) from
        dite_eq_right hboth.2]
    exact ⟨labelCoord_vertexLabel_lt_of_edge (uninsertIdx_lt_uninsertIdx hboth.1 hboth.2 hxy) rfl,
      fun hn ↦ False.elim (hn hboth)⟩
  · injection hcol with hc; subst hc
    exact ⟨h2, fun _ ↦ Nat.le_of_not_lt fun hlt2 ↦ h1 ⟨h2, hlt2⟩⟩
  · injection hcol with hc; subst hc
    have hlt2 : (targetVertexLabel c L₀ x).2 < (targetVertexLabel c L₀ y).2 := by
      by_contra hge2; exact hnot_ge ⟨Nat.le_of_not_lt h2, Nat.le_of_not_lt hge2⟩
    exact ⟨hlt2, fun _ ↦ Nat.le_of_not_lt h2⟩

/-- The forced partial coloring `forcedPartialColoring c L₀` introduces no non-transitive triples
whenever `c` is transitive and `L₀` does not already appear as a vertex label of `c`. -/
theorem isPartialTransColoring_forcedPartialColoring {N : ℕ} {c : Fin N → Fin N → Bool}
    {L₀ : ℕ × ℕ} (hc : IsTransColoring c) (hmiss : ∀ u : Fin N, vertexLabel c u ≠ L₀) :
    IsPartialTransColoring (forcedPartialColoring c L₀) := by
  intro x y z b hxy hyz h1 h2 h3
  have hxz : x < z := hxy.trans hyz
  obtain ⟨hxy_lt, hxy_le⟩ := forcedPartialColoring_eq_some hmiss hxy h1
  obtain ⟨hyz_lt, hyz_le⟩ := forcedPartialColoring_eq_some hmiss hyz h2
  obtain ⟨hxz_lt, hxz_le⟩ := forcedPartialColoring_eq_some hmiss hxz h3
  simp only [Bool.not_not] at hxz_le
  let idx := insertVertexIdx c L₀
  by_cases hx : x = idx
  · have := hxz_le (fun h ↦ h.1 hx); omega
  · by_cases hy : y = idx
    · have := hxy_le (fun h ↦ h.2 hy); have := hyz_le (fun h ↦ h.1 hy); omega
    · by_cases hz : z = idx
      · have := hxz_le (fun h ↦ h.2 hz); omega
      · unfold forcedPartialColoring at h1 h2 h3
        rw [dite_eq_left ⟨hx, hy⟩] at h1
        rw [dite_eq_left ⟨hy, hz⟩] at h2
        rw [dite_eq_left ⟨hx, hz⟩] at h3
        injection h1 with hc1; injection h2 with hc2; injection h3 with hc3
        have htr := hc (uninsertIdx_lt_uninsertIdx hx hy hxy)
          (uninsertIdx_lt_uninsertIdx hy hz hyz) hc1 hc2
        rw [htr] at hc3; cases b <;> exact Bool.noConfusion hc3

private lemma labelCoord_target_lt_of_extends {N : ℕ} {c : Fin N → Fin N → Bool} {L₀ : ℕ × ℕ}
    (hmiss : ∀ u : Fin N, vertexLabel c u ≠ L₀) {cPlus : Fin (N + 1) → Fin (N + 1) → Bool}
    (hext : ExtendsPartialColoring (forcedPartialColoring c L₀) cPlus) {x y : Fin (N + 1)}
    {b : Bool} (hxy : x < y) (hcol : cPlus x y = b) :
    labelCoord b (targetVertexLabel c L₀ x) < labelCoord b (targetVertexLabel c L₀ y) := by
  have hnot_ge := not_targetVertexLabel_ge_of_lt hmiss hxy
  by_cases hboth : x ≠ insertVertexIdx c L₀ ∧ y ≠ insertVertexIdx c L₀
  · have hpc : forcedPartialColoring c L₀ x y =
        some (c (uninsertIdx _ x hboth.1) (uninsertIdx _ y hboth.2)) := by
      unfold forcedPartialColoring; exact dite_eq_left hboth
    have hc_uv : c (uninsertIdx _ x hboth.1) (uninsertIdx _ y hboth.2) = b :=
      (hext hxy hpc).symm.trans hcol
    rw [show targetVertexLabel c L₀ x = vertexLabel c (uninsertIdx _ x hboth.1) from
        dite_eq_right hboth.1,
      show targetVertexLabel c L₀ y = vertexLabel c (uninsertIdx _ y hboth.2) from
        dite_eq_right hboth.2]
    exact labelCoord_vertexLabel_lt_of_edge (uninsertIdx_lt_uninsertIdx hboth.1 hboth.2 hxy) hc_uv
  · cases b
    · by_contra hle2
      have hlt1 : (targetVertexLabel c L₀ x).1 < (targetVertexLabel c L₀ y).1 := by
        by_contra hle1; exact hnot_ge ⟨Nat.le_of_not_lt hle1, Nat.le_of_not_lt hle2⟩
      have hpc : forcedPartialColoring c L₀ x y = some true := by
        unfold forcedPartialColoring
        rw [dite_eq_right hboth, ite_eq_right (fun h ↦ hle2 h.2), ite_eq_left hlt1]
      have := hext hxy hpc; rw [hcol] at this; exact Bool.noConfusion this
    · by_contra hle1
      dsimp only [labelCoord] at hle1
      have hpc : forcedPartialColoring c L₀ x y = some false := by
        unfold forcedPartialColoring
        rw [dite_eq_right hboth, ite_eq_right (fun h ↦ hle1 h.1), ite_eq_right hle1]
      have := hext hxy hpc; rw [hcol] at this; exact Bool.noConfusion this

/-- Every total 2-coloring `cPlus` extending `forcedPartialColoring c L₀` remains `(kr, lb)`-path
free whenever `c` is `(kr, lb)`-path-free and `L₀ ∈ [1, kr] × [1, lb]` is missing from the labels
of `c`. -/
theorem isPathFree_of_extends_forcedPartialColoring {N : ℕ} {c : Fin N → Fin N → Bool}
    {kr lb : ℕ} (hfree : IsPathFree c kr lb) {L₀ : ℕ × ℕ}
    (hL₀_lo : 1 ≤ L₀.1 ∧ 1 ≤ L₀.2) (hL₀_hi : L₀.1 ≤ kr ∧ L₀.2 ≤ lb)
    (hmiss : ∀ u : Fin N, vertexLabel c u ≠ L₀)
    {cPlus : Fin (N + 1) → Fin (N + 1) → Bool}
    (hext : ExtendsPartialColoring (forcedPartialColoring c L₀) cPlus) :
    IsPathFree cPlus kr lb := by
  have hall_c := isPathFree_iff_forall_vertexLabel_le.mp hfree
  have hcoord_bound : ∀ (b : Bool) (z : Fin (N + 1)),
      labelCoord b (vertexLabel cPlus z) ≤ labelCoord b (targetVertexLabel c L₀ z) := by
    intro b z
    let p := maxMonoPathLen cPlus b z
    obtain ⟨f, hfz, hfcol⟩ : HasMonoPathEndingAt cPlus b z p :=
      hasMonoPathEndingAt_maxMonoPathLen cPlus b z
    have hind : ∀ m (hm : m < p + 1),
        1 + m ≤ labelCoord b (targetVertexLabel c L₀ (f ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        unfold targetVertexLabel
        split_ifs <;> cases b <;> simp only [labelCoord, vertexLabel_def] <;> omega
      | succ m ih =>
        intro hm
        have hm' : m < p + 1 := Nat.lt_of_succ_lt hm
        have hlt_edge : f ⟨m, hm'⟩ < f ⟨m + 1, hm⟩ :=
          f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m))
        have hstep := labelCoord_target_lt_of_extends hmiss hext hlt_edge
          (hfcol ⟨m, Nat.lt_of_succ_lt_succ hm⟩)
        have hprev := ih hm'
        omega
    have hlast : labelCoord b (vertexLabel cPlus z) = 1 + p := by
      cases b <;> rfl
    rw [hlast, ← hfz]
    exact hind p (Nat.lt_succ_self p)
  rw [isPathFree_iff_forall_vertexLabel_le]
  intro z
  have hhi : (targetVertexLabel c L₀ z).1 ≤ kr ∧ (targetVertexLabel c L₀ z).2 ≤ lb := by
    unfold targetVertexLabel
    split_ifs
    · exact hL₀_hi
    · exact hall_c _
  exact ⟨(hcoord_bound true z).trans hhi.1, (hcoord_bound false z).trans hhi.2⟩

/-- Whenever `N < kr * lb`, there exists a componentwise minimal missing vertex label
`L₀ ∈ [1, kr] × [1, lb]` for `c : Fin N → Fin N → Bool`: `L₀` is not achieved by `vertexLabel c`,
while every strictly smaller label `p` in `[1, kr] × [1, lb]` (`p ≤ L₀` and `p ≠ L₀`) is
achieved. -/
theorem exists_minimal_missing_vertexLabel {N kr lb : ℕ} (c : Fin N → Fin N → Bool)
    (hN : N < kr * lb) :
    ∃ L₀ : ℕ × ℕ, (1 ≤ L₀.1 ∧ 1 ≤ L₀.2) ∧ (L₀.1 ≤ kr ∧ L₀.2 ≤ lb) ∧
      (∀ u : Fin N, vertexLabel c u ≠ L₀) ∧
      ∀ p : ℕ × ℕ, (1 ≤ p.1 ∧ 1 ≤ p.2) → p ≤ L₀ → p ≠ L₀ →
        ∃ u : Fin N, vertexLabel c u = p := by
  let box : Finset (ℕ × ℕ) := Finset.Icc 1 kr ×ˢ Finset.Icc 1 lb
  let used : Finset (ℕ × ℕ) := Finset.univ.image (vertexLabel c)
  have hcard_box : box.card = kr * lb := by simp [box, Finset.card_product, Nat.card_Icc]
  have hcard_used : used.card ≤ N := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := vertexLabel c)
  have hne : (box \ used).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    omega
  obtain ⟨L₀, hL₀_mem, hL₀_min⟩ := Finset.exists_min_image (box \ used) (fun p ↦ p.1 + p.2) hne
  obtain ⟨hL₀_box, hL₀_not_used⟩ := Finset.mem_sdiff.mp hL₀_mem
  obtain ⟨hL₀_1, hL₀_2⟩ := Finset.mem_product.mp hL₀_box
  rw [Finset.mem_Icc] at hL₀_1 hL₀_2
  refine ⟨L₀, ⟨hL₀_1.1, hL₀_2.1⟩, ⟨hL₀_1.2, hL₀_2.2⟩,
    fun u hu ↦ hL₀_not_used (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩),
    fun p hp_lo hp_le hp_ne ↦ ?_⟩
  have hp_le1 : p.1 ≤ L₀.1 := hp_le.1
  have hp_le2 : p.2 ≤ L₀.2 := hp_le.2
  have hp_box : p ∈ box := Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp_lo.1, hp_le1.trans hL₀_1.2⟩,
      Finset.mem_Icc.mpr ⟨hp_lo.2, hp_le2.trans hL₀_2.2⟩⟩
  have hsum_lt : p.1 + p.2 < L₀.1 + L₀.2 := by
    have hne_coord : p.1 ≠ L₀.1 ∨ p.2 ≠ L₀.2 := by
      by_contra hall; push Not at hall; exact hp_ne (Prod.ext hall.1 hall.2)
    omega
  have hp_used : p ∈ used := by
    by_contra hp_not_used
    exact (hL₀_min p (Finset.mem_sdiff.mpr ⟨hp_box, hp_not_used⟩)).not_gt hsum_lt
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hp_used
  exact ⟨u, hu⟩

/-- Any `(k, l)`-sequence-saturated list of real numbers has length at least `(k - 1) * (l - 1)`. -/
theorem IsSeqSaturated.length_ge {s : List ℝ} {k l : ℕ} (hs : IsSeqSaturated s k l) :
    (k - 1) * (l - 1) ≤ s.length := by
  by_contra hlt
  have hlt' : s.length < (k - 1) * (l - 1) := Nat.lt_of_not_ge hlt
  set kr := k - 1; set lb := l - 1
  have hk_eq : kr + 1 = k := by
    by_contra hk0; have : kr = 0 := by omega
    rw [this, zero_mul] at hlt'; exact Nat.not_lt_zero _ hlt'
  have hl_eq : lb + 1 = l := by
    by_contra hl0; have : lb = 0 := by omega
    rw [this, mul_zero] at hlt'; exact Nat.not_lt_zero _ hlt'
  have hnodup : s.Nodup := hs.1.1
  have hpath_free : IsPathFree (seqColoring s) kr lb := by
    rw [← isSeqFree_iff_isPathFree_seqColoring hnodup, hk_eq, hl_eq]; exact hs.1
  obtain ⟨L₀, hL₀_lo, hL₀_hi, hmiss, -⟩ :=
    exists_minimal_missing_vertexLabel (seqColoring s) hlt'
  have hpc_trans : IsPartialTransColoring (forcedPartialColoring (seqColoring s) L₀) :=
    isPartialTransColoring_forcedPartialColoring (isTransColoring_seqColoring hnodup) hmiss
  let idx := insertVertexIdx (seqColoring s) L₀
  have hstar : ∀ ⦃x y : Fin (s.length + 1)⦄,
      x < y → forcedPartialColoring (seqColoring s) L₀ x y = none → x = idx ∨ y = idx := by
    intro x y _ hnone; by_contra hnot; push Not at hnot
    unfold forcedPartialColoring at hnone
    rw [dite_eq_left hnot] at hnone; exact absurd hnone (by simp)
  obtain ⟨cPlus, hcPlus_trans, hcPlus_ext⟩ :=
    exists_transColoring_extending_of_star_uncolored hpc_trans idx hstar
  have hcPlus_free : IsPathFree cPlus kr lb :=
    isPathFree_of_extends_forcedPartialColoring hpath_free hL₀_lo hL₀_hi hmiss hcPlus_ext
  have hext_seq : ∀ ⦃u v : Fin s.length⦄, u < v →
      cPlus (idx.succAbove u) (idx.succAbove v) = seqColoring s u v := by
    intro u v huv
    have hboth : idx.succAbove u ≠ idx ∧ idx.succAbove v ≠ idx :=
      ⟨idx.succAbove_ne u, idx.succAbove_ne v⟩
    have hpc : forcedPartialColoring (seqColoring s) L₀ (idx.succAbove u) (idx.succAbove v) =
        some (seqColoring s u v) := by
      unfold forcedPartialColoring; rw [dite_eq_left hboth, uninsertIdx_succAbove,
        uninsertIdx_succAbove]
    exact hcPlus_ext (idx.strictMono_succAbove huv) hpc
  obtain ⟨x, hx_not_mem, hnodup', hcol'⟩ :=
    exists_insertIdx_realizing_transColoring hnodup idx cPlus hcPlus_trans hext_seq
  have hlen' : (s.insertIdx idx.val x).length = s.length + 1 :=
    List.length_insertIdx_of_le_length (a := x) (Nat.le_of_lt_succ idx.isLt)
  have hins_path_free : IsPathFree (seqColoring (s.insertIdx idx.val x)) kr lb := by
    have hmap : ∀ b p, HasMonoPath (seqColoring (s.insertIdx idx.val x)) b p →
        HasMonoPath cPlus b p := by
      rintro b p ⟨f, hf⟩
      let e : Fin (s.insertIdx idx.val x).length ≃o Fin (s.length + 1) := Fin.castOrderIso hlen'
      refine ⟨f.trans e.toOrderEmbedding, fun a ↦ ?_⟩
      have hlt_a : f a.castSucc < f a.succ := f.strictMono Fin.castSucc_lt_succ
      exact (hcol' hlen' hlt_a).symm.trans (hf a)
    exact ⟨fun hr ↦ hcPlus_free.1 (hmap true kr hr), fun hb ↦ hcPlus_free.2 (hmap false lb hb)⟩
  have hins_seq_free : IsSeqFree (s.insertIdx idx.val x) k l := by
    rw [← hk_eq, ← hl_eq, isSeqFree_iff_isPathFree_seqColoring hnodup']; exact hins_path_free
  exact hs.2 x hx_not_mem idx.val (Nat.le_of_lt_succ idx.isLt) hins_seq_free

/-- **Monotone sequence saturation equals the Ramsey number**: for all integers `1 ≤ k` and
`1 ≤ l`, the saturation number `satSeq k l` equals `ramSeq k l`. -/
theorem satSeq_eq_ramSeq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satSeq k l = ramSeq k l := by
  apply le_antisymm (satSeq_le_ramSeq hk hl)
  rw [satSeq_def, ramSeq_eq hk hl]
  exact le_csInf (nonempty_setOf_isSeqSaturated hk hl) fun _ ⟨_, hlen, hs⟩ ↦ hlen ▸ hs.length_ge

/-- Explicit value of the monotone sequence saturation number: for all `1 ≤ k` and `1 ≤ l`,
`satSeq k l = (k - 1) * (l - 1)`. -/
theorem satSeq_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satSeq k l = (k - 1) * (l - 1) := by
  rw [satSeq_eq_ramSeq hk hl, ramSeq_eq hk hl]

/-- Concrete intended-domain non-vacuity witness: the real list `[2, 1, 4, 3]` is
`(3, 3)`-sequence-saturated and `satSeq 3 3 = 4`. -/
theorem isSeqSaturated_two_one_four_three_and_satSeq_three_three :
    IsSeqSaturated ([2, 1, 4, 3] : List ℝ) 3 3 ∧ satSeq 3 3 = 4 := by
  refine ⟨?_, by rw [satSeq_eq (by omega) (by omega)]⟩
  apply IsSeqFree.isSeqSaturated_of_length_eq _ rfl
  have htriples : ∀ f : Fin 3 ↪o Fin 4,
      ((f 0).val = 0 ∧ (f 1).val = 1 ∧ (f 2).val = 2) ∨
      ((f 0).val = 0 ∧ (f 1).val = 1 ∧ (f 2).val = 3) ∨
      ((f 0).val = 0 ∧ (f 1).val = 2 ∧ (f 2).val = 3) ∨
      ((f 0).val = 1 ∧ (f 1).val = 2 ∧ (f 2).val = 3) := by
    intro f
    have h01 : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
    have h2 : (f 2).val < 4 := (f 2).isLt
    omega
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hasIncSubseq_iff_exists_strictMono]
    rintro ⟨f, hf⟩
    have hf01 : ([2, 1, 4, 3] : List ℝ)[(f 0).val] < ([2, 1, 4, 3] : List ℝ)[(f 1).val] :=
      hf (by decide : (0 : Fin 3) < 1)
    have hf12 : ([2, 1, 4, 3] : List ℝ)[(f 1).val] < ([2, 1, 4, 3] : List ℝ)[(f 2).val] :=
      hf (by decide : (1 : Fin 3) < 2)
    rcases htriples f with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [h0, h1, h2, List.getElem_cons_zero, List.getElem_cons_succ] at hf01 hf12 <;>
      linarith
  · rw [hasDecSubseq_iff_exists_strictAnti]
    rintro ⟨f, hf⟩
    have hf01 : ([2, 1, 4, 3] : List ℝ)[(f 1).val] < ([2, 1, 4, 3] : List ℝ)[(f 0).val] :=
      hf (by decide : (0 : Fin 3) < 1)
    have hf12 : ([2, 1, 4, 3] : List ℝ)[(f 2).val] < ([2, 1, 4, 3] : List ℝ)[(f 1).val] :=
      hf (by decide : (1 : Fin 3) < 2)
    rcases htriples f with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [h0, h1, h2, List.getElem_cons_zero, List.getElem_cons_succ] at hf01 hf12 <;>
      linarith

end VertexLabelingSaturation

end Papers.arxiv_2312_01223

end
