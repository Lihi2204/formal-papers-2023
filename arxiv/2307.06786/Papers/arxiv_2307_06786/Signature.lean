module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen O'Hara, Dennis Stanton, "Notes for
   Neighborly Partitions", arXiv:2307.06786v1, https://arxiv.org/abs/2307.06786v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2307_06786/README.md. -/

public import Papers.arxiv_2307_06786.Defs
import all Papers.arxiv_2307_06786.Defs

/-! # Signatures of Neighborly Partitions (`arXiv:2307.06786`, §§2–3)
Formalizes Section 2 and the Section 3 Goal (2) reduction of O'Hara–Stanton (`arXiv:2307.06786`):
1. **Ordered-pair bijection (`neighborlyPartitionEquiv`)**: equivalence between neighborly
   `Nat.Partition N` and `{p : NeighborlyPair // p.weight = N}`.
2. **Chain polynomial and Proposition 2.8 (`\label{chainsign}`, `\label{Fib}`)**: `chainPoly n`,
   its recurrence, binomial expansion, Equation (2.1), **Example 2.9**, and `chainSign n` mod `3`.
3. **Graph signature (`\label{newprop}`, `\label{mainsig}`)**: **Proposition 2.11**, **Example
   2.12**, **Theorem 2.16**, **Remark 2.17**, and the Section 3 Goal (2) reduction. -/

public section

namespace Papers.arxiv_2307_06786
open scoped BigOperators PowerSeries
open Finset Polynomial
/-! ## §2.1 Equivalence Between Neighborly `Nat.Partition` and `NeighborlyPair` -/
private theorem count_finset_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) : Multiset.count
  x s.val = if x ∈ s then 1 else 0 := by
  split_ifs with h; exacts [le_antisymm (Multiset.nodup_iff_count_le_one.mp s.nodup x)
    (Multiset.count_pos.mpr h), Multiset.count_eq_zero.mpr h]
@[simp] theorem NeighborlyPair.ofPartition_mu1 {N : ℕ} (π : Nat.Partition N) (h :
  IsNeighborlyPartition π) : (NeighborlyPair.ofPartition π h).mu1 = π.parts.toFinset := by rfl
@[simp] theorem NeighborlyPair.ofPartition_mu2 {N : ℕ} (π : Nat.Partition N) (h :
  IsNeighborlyPartition π) : (NeighborlyPair.ofPartition π h).mu2 = π.parts.toFinset.filter fun x ↦
  2 ≤ Multiset.count x π.parts := by rfl
/-- The multiset of parts of `NeighborlyPair.ofPartition π h` equals `π.parts`. -/
theorem NeighborlyPair.ofPartition_partsMultiset {N : ℕ} (π : Nat.Partition N) (h :
  IsNeighborlyPartition π) : (NeighborlyPair.ofPartition π h).partsMultiset = π.parts := by
  ext x; rw [partsMultiset_def, Multiset.count_add, count_finset_val, count_finset_val];
  simp only [ofPartition_mu1, ofPartition_mu2, Multiset.mem_toFinset, mem_filter, ←
  Multiset.count_pos]; have hle : Multiset.count x π.parts ≤ 2 := h.1 x; split_ifs <;> omega
/-- Preserving the weight `N` under `NeighborlyPair.ofPartition`. -/
theorem NeighborlyPair.ofPartition_weight {N : ℕ} (π : Nat.Partition N) (h :
  IsNeighborlyPartition π) : (NeighborlyPair.ofPartition π h).weight = N := by
  rw [← (NeighborlyPair.ofPartition π h).toPartition.parts_sum, toPartition_parts, ←
    partsMultiset_def, ofPartition_partsMultiset, π.parts_sum]
/-- Round-trip identity `ofPartition (toPartition p) = p`. -/
@[simp] theorem NeighborlyPair.ofPartition_toPartition (p : NeighborlyPair) :
  NeighborlyPair.ofPartition p.toPartition p.isNeighborlyPartition_toPartition = p := by
  ext x
  · simp only [ofPartition_mu1, toPartition_parts, Multiset.mem_toFinset, Multiset.mem_add,
      Finset.mem_val]; exact ⟨fun h ↦ h.elim id (fun hx ↦ p.mu2_subset hx), fun hx ↦ Or.inl hx⟩
  · simp only [ofPartition_mu2, toPartition_parts, mem_filter, Multiset.mem_toFinset,
      Multiset.mem_add, Finset.mem_val, Multiset.count_add, count_finset_val]; refine ⟨fun ⟨_, hc⟩ ↦
    ?_, fun hx2 ↦ by have hx1 := p.mu2_subset hx2; simp [hx1, hx2]⟩; by_cases hx2 : x ∈ p.mu2
    exacts [hx2, by split_ifs at hc <;> omega]
/-- Round-trip identity `toPartition (ofPartition π h) = π` on part multisets. -/
theorem NeighborlyPair.toPartition_ofPartition {N : ℕ} (π : Nat.Partition N) (h :
  IsNeighborlyPartition π) : (NeighborlyPair.ofPartition π h).toPartition.parts = π.parts := by
  rw [toPartition_parts, ← partsMultiset_def, ofPartition_partsMultiset]
private theorem cast_parts {N : ℕ} (p : NeighborlyPair) (hw : p.weight = N) : (hw ▸ p.toPartition :
  Nat.Partition N).parts = p.toPartition.parts := by subst hw; rfl
/-- **Ordered-pair equivalence (`main.tex:103-105, 117`)**: neighborly partitions `≃` pairs. -/
def neighborlyPartitionEquiv (N : ℕ) : {π : Nat.Partition N // IsNeighborlyPartition π} ≃ {p :
  NeighborlyPair // p.weight = N} where
  toFun π := ⟨NeighborlyPair.ofPartition π.1 π.2, NeighborlyPair.ofPartition_weight π.1 π.2⟩
  invFun p := ⟨p.2 ▸ p.1.toPartition, by rcases p with ⟨p, rfl⟩; exact
    p.isNeighborlyPartition_toPartition⟩
  left_inv := by
    rintro ⟨π, hπ⟩; ext1; apply Nat.Partition.ext; rw [cast_parts,
      NeighborlyPair.toPartition_ofPartition]
  right_inv := by rintro ⟨p, rfl⟩; ext1; exact NeighborlyPair.ofPartition_toPartition p
/-! ## §2.2 Backbone Covering Sets and Reduction of `vertexSpanningEdgeSets` -/
private def bkStarts (mu1 : Finset ℕ) : Finset ℕ := mu1.filter fun x ↦ x + 1 ∈ mu1
@[simp] private theorem mem_bkStarts {mu1 : Finset ℕ} {x : ℕ} : x ∈ bkStarts mu1 ↔ x ∈ mu1 ∧ x + 1 ∈
  mu1 := mem_filter
@[simp] private theorem bkStarts_Icc (k n : ℕ) : bkStarts (Icc k n) = Ico k n := by
  ext z; simp [mem_bkStarts]; omega
private def covSets (B V : Finset ℕ) : Finset (Finset ℕ) := B.powerset.filter fun S ↦ ∀ x ∈ V, ∃ z ∈
  S, z = x ∨ z + 1 = x
@[simp] private theorem mem_covSets {B V S : Finset ℕ} : S ∈ covSets B V ↔ S ⊆ B ∧ ∀ x ∈ V, ∃ z ∈ S,
  z = x ∨ z + 1 = x := by rw [covSets, mem_filter, mem_powerset]
private def covSig (B V : Finset ℕ) : ℤ := ∑ S ∈ covSets B V, (-1 : ℤ) ^ S.card
private def vVal {mu1 mu2 : Finset ℕ} : GraphVertex mu1 mu2 → ℕ := Sum.elim Subtype.val Subtype.val
private def isHangV {mu1 mu2 : Finset ℕ} : GraphVertex mu1 mu2 → Bool := Sum.elim (fun _ ↦ false)
  (fun _ ↦ true)
private def edgeMin {mu1 mu2 : Finset ℕ} (e : Sym2 (GraphVertex mu1 mu2)) : ℕ := Sym2.lift ⟨fun u v
  ↦ min (vVal u) (vVal v), fun _ _ ↦ Nat.min_comm _ _⟩ e
private def isHang {mu1 mu2 : Finset ℕ} (e : Sym2 (GraphVertex mu1 mu2)) : Bool := Sym2.lift ⟨fun u
  v ↦ isHangV u || isHangV v, fun _ _ ↦ Bool.or_comm _ _⟩ e
private theorem edge_structure {mu1 mu2 : Finset ℕ} {e : Sym2 (GraphVertex mu1 mu2)} (he : e ∈
  (partitionGraph mu1 mu2).edgeFinset) : (isHang e = false ∧ ∃ (x y : {x : ℕ // x ∈ mu1}), x.1 =
  edgeMin e ∧ y.1 = edgeMin e + 1 ∧ e = s(Sum.inl x, Sum.inl y)) ∨ (isHang e = true ∧ ∃ (x : {x : ℕ
  // x ∈ mu1}) (y : {y : ℕ // y ∈ mu2}), x.1 = edgeMin e ∧ y.1 = edgeMin e ∧ e = s(Sum.inl x,
  Sum.inr y)) := by
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, partitionGraph_adj] at he; rcases he with
  ⟨x, y, rfl, rfl, hxy | hxy⟩ | (⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩) <;> dsimp [edgeMin,
    vVal]
  · exact Or.inl ⟨rfl, x, y, by omega, by omega, rfl⟩
  · exact Or.inl ⟨rfl, y, x, by omega, by omega, Sym2.eq_swap⟩
  · exact Or.inr ⟨rfl, x, y, by omega, by omega, rfl⟩
  · exact Or.inr ⟨rfl, y, x, by omega, by omega, Sym2.eq_swap⟩
private theorem edge_eq {mu1 mu2 : Finset ℕ} {e₁ e₂ : Sym2 (GraphVertex mu1 mu2)} (he₁ : e₁ ∈
  (partitionGraph mu1 mu2).edgeFinset) (he₂ : e₂ ∈ (partitionGraph mu1 mu2).edgeFinset) (hH : isHang
  e₁ = isHang e₂) (hM : edgeMin e₁ = edgeMin e₂) : e₁ = e₂ := by
  rcases edge_structure he₁ with ⟨h1, ⟨x1, y1, hx1, hy1, hEq1⟩⟩ | ⟨h1, ⟨x1, y1, hx1, hy1, hEq1⟩⟩ <;>
  rcases edge_structure he₂ with ⟨h2, ⟨x2, y2, hx2, hy2, hEq2⟩⟩ | ⟨h2, ⟨x2, y2, hx2, hy2, hEq2⟩⟩
  all_goals first
    | rw [hEq1, hEq2, show x1 = x2 from Subtype.ext (by omega), show y1 = y2 from Subtype.ext
      (by omega)]
    | nomatch h1.symm.trans (hH.trans h2)
private theorem inr_mem_edge_iff {mu1 mu2 : Finset ℕ} {e : Sym2 (GraphVertex mu1 mu2)} (he : e ∈
  (partitionGraph mu1 mu2).edgeFinset) (y : {y : ℕ // y ∈ mu2}) : (Sum.inr y : GraphVertex mu1 mu2)
  ∈ e ↔ isHang e = true ∧ edgeMin e = y.1 := by
  rcases edge_structure he with ⟨hH, ⟨x1, y1, _, _, hEq⟩⟩ | ⟨hH, ⟨x1, y1, _, hy1, hEq⟩⟩
  · rw [hH]; nth_rw 1 [hEq]; rw [Sym2.mem_iff]; simp
  · rw [hH, ← hy1]; nth_rw 1 [hEq]; rw [Sym2.mem_iff]; simp only [reduceCtorEq, Sum.inr.injEq,
      Subtype.ext_iff, false_or, true_and]; exact eq_comm
private theorem inl_mem_edge_iff {mu1 mu2 : Finset ℕ} {e : Sym2 (GraphVertex mu1 mu2)} (he : e ∈
  (partitionGraph mu1 mu2).edgeFinset) (x : {x : ℕ // x ∈ mu1}) : (Sum.inl x : GraphVertex mu1 mu2)
  ∈ e ↔ (isHang e = true ∧ edgeMin e = x.1) ∨ (isHang e = false ∧ (edgeMin e = x.1 ∨ edgeMin e + 1 =
  x.1)) := by
  rcases edge_structure he with ⟨hH, ⟨x1, y1, hx1, hy1, hEq⟩⟩ | ⟨hH, ⟨x1, y1, hx1, _, hEq⟩⟩
  · rw [hH, ← hx1]; nth_rw 1 [hEq]; rw [Sym2.mem_iff]; simp only [Sum.inl.injEq, Subtype.ext_iff,
      Bool.false_eq_true, false_and, true_and, false_or]; omega
  · rw [hH, ← hx1]; nth_rw 1 [hEq]; rw [Sym2.mem_iff]; simp only [Sum.inl.injEq, Subtype.ext_iff,
      reduceCtorEq, or_false, true_and, Bool.true_eq_false, false_and]; exact eq_comm
private theorem edgeMin_mem {mu1 mu2 : Finset ℕ} {e : Sym2 (GraphVertex mu1 mu2)} (he : e ∈
  (partitionGraph mu1 mu2).edgeFinset) : (isHang e = false ∧ edgeMin e ∈ bkStarts mu1) ∨ (isHang e =
  true ∧ edgeMin e ∈ mu2) := by
  rcases edge_structure he with ⟨hH, ⟨x1, y1, hx1, hy1, _⟩⟩ | ⟨hH, ⟨_, y1, _, hy1, _⟩⟩
  exacts [Or.inl ⟨hH, mem_bkStarts.mpr ⟨hx1 ▸ x1.2, hy1 ▸ y1.2⟩⟩, Or.inr ⟨hH, hy1 ▸ y1.2⟩]
private theorem ex_bk {mu1 : Finset ℕ} (mu2 : Finset ℕ) {z : ℕ} (hz : z ∈ bkStarts mu1) : ∃ e ∈
  (partitionGraph mu1 mu2).edgeFinset, isHang e = false ∧ edgeMin e = z := by
  rw [mem_bkStarts] at hz
  refine ⟨s(Sum.inl ⟨z, hz.1⟩, Sum.inl ⟨z + 1, hz.2⟩), ?_, rfl, by change min z (z + 1) = z; omega⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, partitionGraph_adj]; exact Or.inl ⟨⟨z,
    hz.1⟩, ⟨z + 1, hz.2⟩, rfl, rfl, Or.inl rfl⟩
private theorem ex_hang {mu1 mu2 : Finset ℕ} (hsub : mu2 ⊆ mu1) {y : ℕ} (hy : y ∈ mu2) : ∃ e ∈
  (partitionGraph mu1 mu2).edgeFinset, isHang e = true ∧ edgeMin e = y := by
  refine ⟨s(Sum.inl ⟨y, hsub hy⟩, Sum.inr ⟨y, hy⟩), ?_, rfl, Nat.min_self y⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, partitionGraph_adj]; exact Or.inr (Or.inl
    ⟨⟨y, hsub hy⟩, ⟨y, hy⟩, rfl, rfl, rfl⟩)
private def toBk {mu1 mu2 : Finset ℕ} (E : Finset (Sym2 (GraphVertex mu1 mu2))) : Finset ℕ :=
  (E.filter fun e ↦ !isHang e).image edgeMin
private def ofBk (mu1 mu2 : Finset ℕ) (S : Finset ℕ) : Finset (Sym2 (GraphVertex mu1 mu2)) :=
  (partitionGraph mu1 mu2).edgeFinset.filter fun e ↦ isHang e || decide (edgeMin e ∈ S)
private theorem toBk_ofBk {mu1 mu2 S : Finset ℕ} (hS : S ⊆ bkStarts mu1) : toBk (ofBk mu1 mu2 S) = S
  := by
  ext z; simp only [toBk, ofBk, mem_image, mem_filter, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq]; refine ⟨fun ⟨e, ⟨⟨_, h2⟩, h3⟩, hM⟩ ↦ hM ▸ h2.elim (fun hH ↦ False.elim
    (Bool.false_ne_true (h3.symm.trans hH))) id, fun hz ↦ ?_⟩
  obtain ⟨e, he, hH, hM⟩ := ex_bk mu2 (hS hz); exact ⟨e, ⟨⟨he, Or.inr (hM.symm ▸ hz)⟩, hH⟩, hM⟩
private theorem ofBk_toBk {mu1 mu2 : Finset ℕ} {E : Finset (Sym2 (GraphVertex mu1 mu2))} (hE : E ∈
  vertexSpanningEdgeSets (partitionGraph mu1 mu2)) : ofBk mu1 mu2 (toBk E) = E := by
  rw [mem_vertexSpanningEdgeSets] at hE; ext e; simp only [ofBk, toBk, mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, mem_image, Bool.not_eq_true']; refine ⟨fun ⟨he, h⟩ ↦ ?_, fun heE ↦ ⟨hE.1 heE,
    ?_⟩⟩
  · by_cases hH : isHang e = true
    · rcases edgeMin_mem he with ⟨hF, _⟩ | ⟨_, hy⟩
      · exact False.elim (Bool.false_ne_true (hF.symm.trans hH))
      · obtain ⟨e', he'E, hmem⟩ := hE.2 (Sum.inr ⟨edgeMin e, hy⟩); rw [inr_mem_edge_iff (hE.1 he'E)]
          at hmem; exact edge_eq (hE.1 he'E) he (hmem.1.trans hH.symm) hmem.2 ▸ he'E
    · rcases h with hT | ⟨e', ⟨he', hH'⟩, hM'⟩
      · exact False.elim (hH hT)
      · exact edge_eq (hE.1 he') he (hH'.trans (Bool.eq_false_iff.mpr hH).symm) hM' ▸ he'
  · cases hH : isHang e; exacts [Or.inr ⟨e, ⟨heE, hH⟩, rfl⟩, Or.inl rfl]
private theorem toBk_mem {mu1 mu2 : Finset ℕ} {E : Finset (Sym2 (GraphVertex mu1 mu2))} (hE : E ∈
  vertexSpanningEdgeSets (partitionGraph mu1 mu2)) : toBk E ∈ covSets (bkStarts mu1) (mu1 \ mu2) :=
  by
  rw [mem_vertexSpanningEdgeSets] at hE; rw [mem_covSets]; refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [toBk, mem_image, mem_filter, Bool.not_eq_true'] at hz; rcases hz with ⟨e, ⟨heE, hH⟩,
      rfl⟩; exact (edgeMin_mem (hE.1 heE)).elim And.right fun ⟨hT, _⟩ ↦ by nomatch hH.symm.trans hT
  · rw [mem_sdiff] at hx; obtain ⟨e, heE, hmem⟩ := hE.2 (Sum.inl ⟨x, hx.1⟩); rw [inl_mem_edge_iff
    (hE.1 heE)] at hmem; rcases hmem with ⟨hH, hM⟩ | ⟨hH, hM⟩
    · rcases edgeMin_mem (hE.1 heE) with ⟨hF, _⟩ | ⟨_, hy⟩
      · exact False.elim (Bool.false_ne_true (hF.symm.trans hH))
      · change edgeMin e = x at hM; exact False.elim (hx.2 (hM ▸ hy))
    · simp only [toBk, mem_image, mem_filter, Bool.not_eq_true']; exact ⟨edgeMin e, ⟨e, ⟨heE, hH⟩,
        rfl⟩, hM⟩
private theorem ofBk_mem_vs {mu1 mu2 S : Finset ℕ} (hsub : mu2 ⊆ mu1) (hS : S ∈ covSets (bkStarts
  mu1) (mu1 \ mu2)) : ofBk mu1 mu2 S ∈ vertexSpanningEdgeSets (partitionGraph mu1 mu2) := by
  rw [mem_covSets] at hS; rw [mem_vertexSpanningEdgeSets]; refine ⟨filter_subset _ _, ?_⟩
  rintro (⟨x, hx⟩ | ⟨y, hy⟩)
  · by_cases hx2 : x ∈ mu2
    · obtain ⟨e, he, hH, hM⟩ := ex_hang hsub hx2; exact ⟨e, by simp [ofBk, he, hH],
        (inl_mem_edge_iff he ⟨x, hx⟩).mpr (Or.inl ⟨hH, hM⟩)⟩
    · obtain ⟨z, hzS, hz⟩ := hS.2 x (mem_sdiff.mpr ⟨hx, hx2⟩); obtain ⟨e, he, hH, hM⟩ := ex_bk mu2
        (hS.1 hzS); exact ⟨e, by simp [ofBk, he, hM, hzS], (inl_mem_edge_iff he ⟨x, hx⟩).mpr (Or.inr
        ⟨hH, hM.symm ▸ hz⟩)⟩
  · obtain ⟨e, he, hH, hM⟩ := ex_hang hsub hy; exact ⟨e, by simp [ofBk, he, hH], (inr_mem_edge_iff
      he ⟨y, hy⟩).mpr ⟨hH, hM⟩⟩
private theorem card_ofBk {mu1 mu2 S : Finset ℕ} (hsub : mu2 ⊆ mu1) (hS : S ⊆ bkStarts mu1) : (ofBk
  mu1 mu2 S).card = S.card + mu2.card := by
  rw [← card_filter_add_card_filter_not (s := ofBk mu1 mu2 S) (fun e ↦ !isHang e)]; congr 1
  · rw [← congrArg Finset.card (toBk_ofBk (mu2 := mu2) hS), toBk, card_image_of_injOn]; intro e₁ he₁
      e₂ he₂ hM; simp only [ofBk, mem_filter, Bool.not_eq_true', mem_coe] at he₁ he₂; exact edge_eq
      he₁.1.1 he₂.1.1 (he₁.2.trans he₂.2.symm) hM
  · have himg : ((ofBk mu1 mu2 S).filter fun e ↦ ¬(!isHang e) = true).image edgeMin = mu2 := by
      ext y; simp only [ofBk, mem_image, mem_filter, Bool.not_eq_true', Bool.not_eq_false,
        Bool.or_eq_true, decide_eq_true_eq]; refine ⟨fun ⟨e, ⟨⟨he, _⟩, hH⟩, hM⟩ ↦ ?_, fun hy ↦ ?_⟩
      · exact (edgeMin_mem he).elim (fun ⟨hF, _⟩ ↦ by nomatch hF.symm.trans hH) (fun ⟨_, hy⟩ ↦ hM ▸
          hy)
      · obtain ⟨e, he, hH, hM⟩ := ex_hang hsub hy; exact ⟨e, ⟨⟨he, Or.inl hH⟩, hH⟩, hM⟩
    rw [← congrArg Finset.card himg, card_image_of_injOn]; intro e₁ he₁ e₂ he₂ hM; simp only [ofBk,
      mem_filter, Bool.not_eq_true', Bool.not_eq_false, mem_coe] at he₁ he₂; exact edge_eq he₁.1.1
      he₂.1.1 (he₁.2.trans he₂.2.symm) hM
private theorem sum_vs {α : Type*} [AddCommMonoid α] {mu1 mu2 : Finset ℕ} (hsub : mu2 ⊆ mu1) (f : ℕ
  → α) : ∑ E ∈ vertexSpanningEdgeSets (partitionGraph mu1 mu2), f E.card = ∑ S ∈ covSets (bkStarts
  mu1) (mu1 \ mu2), f (S.card + mu2.card) := sum_bij (fun E _ ↦
  toBk E) (fun _ hE ↦ toBk_mem hE) (fun E₁ hE₁ E₂ hE₂ hEq ↦ by rw [← ofBk_toBk hE₁, ← ofBk_toBk hE₂,
    hEq]) (fun S hS ↦ ⟨ofBk mu1 mu2 S, ofBk_mem_vs hsub hS, toBk_ofBk (mem_covSets.mp hS).1⟩) (fun E
    hE ↦ by
      have hc := card_ofBk hsub (mem_covSets.mp (toBk_mem hE)).1; rw [ofBk_toBk hE] at hc; rw [hc])
private theorem sig_pGraph {mu1 mu2 : Finset ℕ} (hsub : mu2 ⊆ mu1) : graphSignature (partitionGraph
  mu1 mu2) = (-1 : ℤ) ^ mu2.card * covSig (bkStarts mu1) (mu1 \ mu2) := by
  rw [graphSignature_def, sum_vs hsub, covSig, mul_sum]; exact sum_congr rfl fun S _ ↦
    by rw [pow_add, mul_comm]
/-! ## §2.3 Chain Polynomial `B_n(x)`, Equation (2.1), and Proposition 2.8 -/
/-- **Chain polynomial `B_n(x)` (`main.tex:189-193`)**: edge generating polynomial on `VS(G_n)`. -/
noncomputable def chainPoly (n : ℕ) : Polynomial ℤ := ∑ E ∈ vertexSpanningEdgeSets (chainGraph n),
  monomial E.card 1
/-- Definitional formula for `chainPoly`. -/
theorem chainPoly_def (n : ℕ) : chainPoly n = ∑ E ∈ vertexSpanningEdgeSets (chainGraph n), monomial
  E.card 1 := by rfl
/-- Evaluating `chainPoly n` at `-1` recovers `chainSign n = B_n` (`main.tex:192, 208`). -/
@[simp] theorem eval_neg_one_chainPoly (n : ℕ) : (chainPoly n).eval (-1) = chainSign n := by
  rw [chainPoly_def, chainSign_def, graphSignature_def, ← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun E _ ↦ by simp
/-- **Example 2.9 (`main.tex:177-186`)**: The `5`-edge chain has `5` spanning forests, `B_5 = 1`. -/
theorem example2_9_chain5 : (vertexSpanningEdgeSets (chainGraph 5)).card = 5 ∧ chainSign 5 = 1 := by
  decide
private theorem cPoly_cov (n : ℕ) : chainPoly n = ∑ S ∈ covSets (Icc 1 n) (Icc 1 (n + 1)), monomial
  S.card 1 := by
  rw [chainPoly_def]; change ∑ E ∈ vertexSpanningEdgeSets (partitionGraph (Icc 1 (n + 1)) ∅),
    monomial E.card 1 = _; rw [sum_vs (empty_subset _) (fun c ↦ monomial c (1 : ℤ)), bkStarts_Icc,
    show Ico 1 (n + 1) = Icc 1 n by ext z; simp]; simp
private theorem cSign_cov (n : ℕ) : chainSign n = covSig (Icc 1 n) (Icc 1 (n + 1)) := by
  rw [chainSign_def]; change graphSignature (partitionGraph (Icc 1 (n + 1)) ∅) = _; rw [sig_pGraph
    (empty_subset _), bkStarts_Icc, show Ico 1 (n + 1) = Icc 1 n by ext z; simp]; simp
@[simp] theorem chainPoly_zero : chainPoly 0 = 0 := by
  rw [cPoly_cov, show covSets (Icc 1 0) (Icc 1 1) = ∅ by decide, sum_empty]
@[simp] theorem chainPoly_one : chainPoly 1 = X := by
  rw [cPoly_cov, show covSets (Icc 1 1) (Icc 1 2) = {{1}} by decide, sum_singleton, card_singleton,
    ← X_pow_eq_monomial, pow_one]
@[simp] theorem chainPoly_two : chainPoly 2 = X ^ 2 := by
  rw [cPoly_cov, show covSets (Icc 1 2) (Icc 1 3) = {{1, 2}} by decide, sum_singleton, show ({1, 2}
    : Finset ℕ).card = 2 by decide, X_pow_eq_monomial]
@[simp] theorem chainSign_zero : chainSign 0 = 0 := by decide
@[simp] theorem chainSign_one : chainSign 1 = -1 := by decide
@[simp] theorem chainSign_two : chainSign 2 = 1 := by decide
@[simp] theorem chainSign_three : chainSign 3 = 0 := by decide
private theorem sum_forced {α : Type*} [AddCommMonoid α] {B V : Finset ℕ} {v₀ z₀ : ℕ} (hv₀ : v₀ ∈ V)
  (hz₀ : z₀ ∈ B) (huniq : ∀ z ∈ B, (z = v₀ ∨ z + 1 = v₀) ↔ z = z₀) (f : ℕ → α) : ∑ S ∈ covSets B V,
  f S.card = ∑ S ∈ covSets (B.erase z₀) ((V.erase z₀).erase (z₀ + 1)), f (S.card + 1) := by
  have hz_mem : ∀ {S}, S ∈ covSets B V → z₀ ∈ S := fun hS ↦ by
    obtain ⟨z, hzS, hz⟩ := (mem_covSets.mp hS).2 v₀ hv₀; exact ((huniq z ((mem_covSets.mp hS).1
      hzS)).mp hz) ▸ hzS
  refine sum_bij (fun S _ ↦ S.erase z₀) ?_ ?_ ?_ fun S hS ↦ by rw [← card_erase_add_one (hz_mem hS)]
  · intro S hS; rw [mem_covSets] at hS ⊢; refine ⟨fun z hz ↦ mem_erase.mpr ⟨ne_of_mem_erase hz, hS.1
      (mem_of_mem_erase hz)⟩, fun x hx ↦ ?_⟩; have hx1 : x ≠ z₀ + 1 := ne_of_mem_erase hx; have hx2
      : x ≠ z₀ := ne_of_mem_erase (mem_of_mem_erase hx); obtain ⟨z, hzS, hz⟩ := hS.2 x
      (mem_of_mem_erase (mem_of_mem_erase hx)); exact ⟨z, mem_erase.mpr ⟨by omega, hzS⟩, hz⟩
  · intro S₁ hS₁ S₂ hS₂ hEq; rw [← insert_erase (hz_mem hS₁), ← insert_erase (hz_mem hS₂), hEq]
  · intro S' hS'; rw [mem_covSets] at hS'; have hz_notMem : z₀ ∉ S' := fun h ↦ ne_of_mem_erase
      (hS'.1 h) rfl; refine ⟨insert z₀ S', mem_covSets.mpr ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩,
      erase_insert hz_notMem⟩
    · exact (mem_insert.mp hz).elim (fun h ↦ h ▸ hz₀) (fun hz' ↦ mem_of_mem_erase (hS'.1 hz'))
    · by_cases hxz : z₀ = x ∨ z₀ + 1 = x
      · exact ⟨z₀, mem_insert_self z₀ S', hxz⟩
      · obtain ⟨z, hzS', hz⟩ := hS'.2 x (mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, hx⟩⟩);
          exact ⟨z, mem_insert_of_mem hzS', hz⟩
private theorem sum_ins {α : Type*} [AddCommMonoid α] {k b : ℕ} {V : Finset ℕ} (hkb : k ≤ b) (f : ℕ
  → α) : ∑ S ∈ covSets (Ico k (b + 1)) (insert (b + 1) V), f S.card = ∑ S ∈ covSets (Ico k b)
  ((V.erase b).erase (b + 1)), f (S.card + 1) := by
  rw [sum_forced (mem_insert_self (b + 1) V) (mem_Ico.mpr ⟨hkb, Nat.lt_succ_self b⟩) (fun z hz ↦ by
    have := mem_Ico.mp hz; omega), show (Ico k (b + 1)).erase b = Ico k b by
    ext z; simp; omega, show ((insert (b + 1) V).erase b).erase (b + 1) =
    (V.erase b).erase (b + 1) by ext x; simp; tauto]
/-- **Recurrence for `chainPoly` (`main.tex:194-205`)**: `B_n(x) = x B_{n-1}(x) + x B_{n-2}(x)`. -/
theorem chainPoly_recurrence {n : ℕ} (hn : 3 ≤ n) : chainPoly n = X * chainPoly (n - 1) + X *
  chainPoly (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; change chainPoly (m + 3) = X * chainPoly (m
    + 2) + X * chainPoly (m + 1); rw [cPoly_cov (m + 3), cPoly_cov (m + 2), cPoly_cov (m + 1)]; have
    hB : Icc 1 (m + 3) = Ico 1 (m + 3 + 1) := (by ext x; simp); have hV : Icc 1 (m + 3 + 1) = insert
    (m + 3 + 1) (Icc 1 (m + 3)) := (by ext x; simp; omega); have hB' : Ico 1 (m + 3) = Icc 1 (m + 2)
    := (by ext x; simp; omega)
  have hV' : ((Icc 1 (m + 3)).erase (m + 3)).erase (m + 3 + 1) = Icc 1 (m + 2) :=
    (by ext x; simp; omega)
  conv_lhs =>
    rw [hB, hV, sum_ins (f := fun c ↦ monomial c (1 : ℤ)) (by omega), hB', hV', ←
      sum_filter_add_sum_filter_not (covSets (Icc 1 (m + 2)) (Icc 1 (m + 2))) (fun S ↦ m + 2 ∈ S)]
  rw [mul_sum, mul_sum]
  have hF1 : (covSets (Icc 1 (m + 2)) (Icc 1 (m + 2))).filter (fun S ↦ m + 2 ∈ S) = covSets (Icc 1
    (m + 2)) (Icc 1 (m + 2 + 1)) := by
    ext S; simp only [mem_filter, mem_covSets, mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, hm2⟩ ↦ ⟨h1, fun x hx ↦ if h : x = m + 3 then ⟨m + 2, hm2, by omega⟩ else
      h2 x ⟨hx.1, by omega⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun x hx ↦ h2 x ⟨hx.1, by omega⟩⟩, ?_⟩⟩
    obtain ⟨z, hzS, hz⟩ := h2 (m + 3) ⟨by omega, by omega⟩; have := mem_Icc.mp (h1 hzS); exact
    (by omega : z = m + 2) ▸ hzS
  have hF2 : (covSets (Icc 1 (m + 2)) (Icc 1 (m + 2))).filter (fun S ↦ m + 2 ∉ S) = covSets (Icc 1
    (m + 1)) (Icc 1 (m + 1 + 1)) := by
    ext S; simp only [mem_filter, mem_covSets, subset_iff, mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hm2⟩ ↦ ⟨fun z hz ↦ by
      have := h1 hz; have : z ≠ m + 2 := fun h ↦ hm2 (h ▸ hz); omega, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨fun z hz ↦ by have := h1 hz; omega, h2⟩, fun hm2 ↦ by have := h1 hm2; omega⟩⟩
  rw [hF1, hF2]; congr 1 <;> refine sum_congr rfl fun S _ ↦ by rw [X_mul_monomial]
private noncomputable def binomSum (n : ℕ) : Polynomial ℤ := ∑ k ∈ range n, ((n - k - 1).choose k :
  Polynomial ℤ) * X ^ (n - k)
private theorem binomSum_half {n : ℕ} (hn : 1 ≤ n) : binomSum n = ∑ k ∈ range ((n - 1) / 2 + 1), ((n
  - k - 1).choose k : Polynomial ℤ) * X ^ (n - k) := by
  symm; refine sum_subset (range_mono (by omega)) fun k hk1 hk2 ↦ ?_
  rw [mem_range] at hk1 hk2; simp [Nat.choose_eq_zero_of_lt (by omega : n - k - 1 < k)]
private theorem binom_add3 (m : ℕ) : binomSum (m + 3) = X * binomSum (m + 2) + X * binomSum (m + 1)
  := by
  have h3 : binomSum (m + 3) = X ^ (m + 3) + ∑ k ∈ range (m + 1), (((m - k + 1).choose (k + 1) : ℕ)
    : Polynomial ℤ) * X ^ (m + 2 - k) := by
    rw [binomSum, sum_range_succ', sum_range_succ]; simp only [Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, show m + 3 - (m + 1 + 1) - 1 < m + 1 + 1 by omega,
      Nat.choose_eq_zero_of_lt, Nat.cast_zero, zero_mul, add_zero]; rw [add_comm]; congr 1; refine
      sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk; rw [show m + 3 - (k + 1) - 1 = m - k + 1 by omega, show m + 3 - (k + 1) =
      m + 2 - k by omega]
  have h2 : X * binomSum (m + 2) = X ^ (m + 3) + ∑ k ∈ range (m + 1), (((m - k).choose (k + 1) : ℕ)
    : Polynomial ℤ) * X ^ (m + 2 - k) := by
    rw [binomSum, sum_range_succ', mul_add, add_comm]; simp only [Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [show X * (X : Polynomial ℤ) ^ (m + 2) = X ^ (m + 3) by
      rw [← pow_succ'], mul_sum]; congr 1; refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk; rw [show m + 2 - (k + 1) - 1 = m - k by omega, mul_left_comm, ← pow_succ',
      show (m + 2 - (k + 1)) + 1 = m + 2 - k by omega]
  have h1 : X * binomSum (m + 1) = ∑ k ∈ range (m + 1), (((m - k).choose k : ℕ) : Polynomial ℤ) * X
    ^ (m + 2 - k) := by
    rw [binomSum, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk; rw [show m + 1 - k - 1 = m - k by omega, mul_left_comm, ← pow_succ', show
      (m + 1 - k) + 1 = m + 2 - k by omega]
  rw [h3, h2, h1, add_assoc, ← sum_add_distrib]; congr 1
  refine sum_congr rfl fun k _ ↦ by
    rw [← add_mul, ← Nat.cast_add, add_comm ((m - k).choose (k + 1)), ← Nat.choose_succ_succ]
private theorem cPoly_binom : ∀ n : ℕ, 1 ≤ n → chainPoly n = binomSum n
  | 0, h => by omega | 1, _ => by simp [binomSum] | 2, _ => by simp [binomSum, sum_range_succ]
  | m + 3, _ => by
    rw [chainPoly_recurrence (by omega), binom_add3]; simp [cPoly_binom (m + 2) (by omega),
      cPoly_binom (m + 1) (by omega)]
/-- **Binomial formula for `chainPoly` (`main.tex:197-199`)**: `B_n(x) = ∑_k C(n-k-1,k) x^{n-k}`. -/
theorem chainPoly_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) : chainPoly n = ∑ k ∈ range ((n - 1) / 2 + 1),
  ((n - k - 1).choose k : Polynomial ℤ) * X ^ (n - k) := by rw [cPoly_binom n hn, binomSum_half hn]
/-- **Generating series `∑_{n≥1} B_n(x) t^n` (`Equation (2.1), \label{Fib}, main.tex:203-205`)**. -/
noncomputable def chainPolySeries : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else
  chainPoly n
/-- **Generating series `∑_{n=1}^∞ B_n t^n` (`main.tex:207-209`)** in `ℤ⟦X⟧`. -/
def chainSignSeries : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else chainSign n
@[simp] theorem coeff_chainPolySeries (n : ℕ) : PowerSeries.coeff n chainPolySeries = if n = 0 then
  0 else chainPoly n := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_chainPolySeries : PowerSeries.constantCoeff chainPolySeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
@[simp] theorem coeff_chainSignSeries (n : ℕ) : PowerSeries.coeff n chainSignSeries = if n = 0 then
  0 else chainSign n := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_chainSignSeries : PowerSeries.constantCoeff chainSignSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
/-- **Equation (2.1) (`\label{Fib}`, `main.tex:203-205`)**: `(∑ B_n(x) t^n)(1 - xt - xt^2) = xt`. -/
theorem chainPolySeries_mul_denom : chainPolySeries * (1 - PowerSeries.C X * PowerSeries.X -
  PowerSeries.C X * PowerSeries.X ^ 2) = PowerSeries.C X * PowerSeries.X := by
  apply PowerSeries.ext; intro n; rw [show chainPolySeries * (1 - PowerSeries.C X * PowerSeries.X -
    PowerSeries.C X * PowerSeries.X ^ 2) = chainPolySeries - PowerSeries.C X * (PowerSeries.X *
    chainPolySeries) - PowerSeries.C X * (PowerSeries.X * (PowerSeries.X * chainPolySeries)) by
    ring]; rcases n with _ | _ | _ | m
  iterate 2 · simp
  · simp; ring
  · change PowerSeries.coeff (m + 3) _ = PowerSeries.coeff (m + 3) _; simp only [map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_chainPolySeries,
      Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ False.elim
      ((by omega : m + 3 ≠ 1) h)), mul_zero]; have hrec := chainPoly_recurrence (n := m + 3)
      (by omega); change chainPoly (m + 3) = X * chainPoly (m + 2) + X * chainPoly (m + 1) at hrec;
      rw [hrec]; ring
/-- **Three-term recurrence for `chainSign` (`main.tex:207-209`)**: `B_n = -B_{n-1} - B_{n-2}`. -/
theorem chainSign_recurrence {n : ℕ} (hn : 3 ≤ n) : chainSign n = -chainSign (n - 1) - chainSign (n
  - 2) := by
  have h := congrArg (Polynomial.eval (-1)) (chainPoly_recurrence hn);
    simp only [eval_neg_one_chainPoly, eval_add, eval_mul, eval_X] at h; omega
/-- **Signed chain generating function (`main.tex:208`)**: `(∑_{n≥1} B_n t^n)(1 + t + t^2) = -t`. -/
theorem chainSignSeries_mul_trinomial : chainSignSeries * (1 + PowerSeries.X + PowerSeries.X ^ 2) =
  -PowerSeries.X := by
  apply PowerSeries.ext; intro n; rw [show chainSignSeries * (1 + PowerSeries.X + PowerSeries.X ^ 2)
    = chainSignSeries + PowerSeries.X * chainSignSeries + PowerSeries.X * (PowerSeries.X *
    chainSignSeries) by ring]; rcases n with _ | _ | _ | m
  iterate 3 · simp [PowerSeries.coeff_X]
  · change PowerSeries.coeff (m + 3) _ = PowerSeries.coeff (m + 3) _; simp only [map_add, map_neg,
      PowerSeries.coeff_succ_X_mul, coeff_chainSignSeries, Nat.succ_ne_zero, ↓reduceIte,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun h ↦ False.elim ((by omega : m + 3 ≠ 1) h))];
      have hrec := chainSign_recurrence (n := m + 3) (by omega); change chainSign (m + 3) =
      -chainSign (m + 2) - chainSign (m + 1) at hrec; omega
/-- **Period-3 generating series (`main.tex:208`)**: `(∑_{n≥1} B_n t^n)(1 - t^3) = -t(1 - t)`. -/
theorem chainSignSeries_mul_one_sub_X_cubed : chainSignSeries * (1 - PowerSeries.X ^ 3) =
  -PowerSeries.X * (1 - PowerSeries.X) := by
  rw [show chainSignSeries * (1 - PowerSeries.X ^ 3) = (chainSignSeries * (1 + PowerSeries.X +
    PowerSeries.X ^ 2)) * (1 - PowerSeries.X) by ring, chainSignSeries_mul_trinomial]
/-- Period-`3` invariance of `chainSign n` for `n ≥ 1` (`main.tex:166-175, 208-210`). -/
theorem chainSign_add_three {n : ℕ} (hn : 1 ≤ n) : chainSign (n + 3) = chainSign n := by
  have h1 := chainSign_recurrence (n := n + 3) (by omega); have h2 := chainSign_recurrence (n := n +
    2) (by omega); change chainSign (n + 3) = -chainSign (n + 2) - chainSign (n + 1) at h1; change
    chainSign (n + 2) = -chainSign (n + 1) - chainSign n at h2; omega
/-- **Proposition 2.8 (`\label{chainsign}`, `main.tex:164-175`)**: `B_n` is `-1, 1, 0` mod `3`. -/
theorem chainSign_eq_ite : ∀ (n : ℕ), 1 ≤ n → chainSign n = if n % 3 = 1 then -1 else if n % 3 = 2
  then 1 else 0
  | 0, h => by omega | 1, _ => by decide | 2, _ => by decide | 3, _ => by decide
  | m + 4, _ => by
    rw [chainSign_add_three (n := m + 1) (by omega), chainSign_eq_ite (m + 1) (by omega), show (m +
      4) % 3 = (m + 1) % 3 by omega]
theorem chainSign_of_mod_three_eq_one {n : ℕ} (h : n % 3 = 1) : chainSign n = -1 := by
  rw [chainSign_eq_ite n (by omega)]; simp [h]
theorem chainSign_of_mod_three_eq_two {n : ℕ} (h : n % 3 = 2) : chainSign n = 1 := by
  rw [chainSign_eq_ite n (by omega)]; simp [h]
theorem chainSign_of_mod_three_eq_zero {n : ℕ} (h : n % 3 = 0) : chainSign n = 0 := by
  rcases eq_or_ne n 0 with rfl | hne; exacts [chainSign_zero,
    by rw [chainSign_eq_ite n (by omega)]; simp [h]]
/-! ## §2.4 Interval Decomposition of `covSig` and Proposition 2.11 -/
private theorem covSig_shift (d : ℕ) (B V : Finset ℕ) : covSig (B.image (· + d)) (V.image (· + d)) =
  covSig B V := by
  unfold covSig; symm; have hinj : Function.Injective (· + d) := fun _ _ h ↦ Nat.add_right_cancel h
  refine sum_bij (fun S _ ↦ S.image (· + d)) ?_ ?_ ?_ (fun S _ ↦
    by rw [card_image_of_injective S hinj])
  · intro S hS; rw [mem_covSets] at hS ⊢; refine ⟨image_subset_image hS.1, fun x hx ↦ ?_⟩;
      rcases mem_image.mp hx with ⟨x₀, hx₀, rfl⟩; obtain ⟨z₀, hz₀, hz⟩ := hS.2 x₀ hx₀; exact ⟨z₀ +
      d, mem_image_of_mem _ hz₀, by omega⟩
  · intro S₁ _ S₂ _ hEq; ext z; simpa [hinj.eq_iff] using mem_image.symm.trans (Iff.of_eq (congrArg
      (z + d ∈ ·) hEq))
  · intro S' hS'; rw [mem_covSets] at hS'; refine ⟨B.filter fun z ↦ z + d ∈ S', mem_covSets.mpr
      ⟨filter_subset _ _, fun x₀ hx₀ ↦ ?_⟩, ?_⟩
    · obtain ⟨z', hz'S', hz'⟩ := hS'.2 (x₀ + d) (mem_image_of_mem _ hx₀); rcases mem_image.mp (hS'.1
        hz'S') with ⟨z₀, hz₀B, rfl⟩; exact ⟨z₀, mem_filter.mpr ⟨hz₀B, hz'S'⟩, by omega⟩
    · ext z'; simp only [mem_image, mem_filter]; refine ⟨by rintro ⟨_, ⟨_, hz'⟩, rfl⟩; exact hz',
        fun hz' ↦ ?_⟩; rcases mem_image.mp (hS'.1 hz') with ⟨z₀, hz₀B, rfl⟩; exact ⟨z₀, ⟨hz₀B, hz'⟩,
        rfl⟩
private theorem image_add_Ico (a b d : ℕ) : (Ico a b).image (· + d) = Ico (a + d) (b + d) := by
  ext x; simp only [mem_image, mem_Ico]; exact ⟨by rintro ⟨z, hz, rfl⟩; omega, fun hx ↦ ⟨x - d, by
    omega, by omega⟩⟩
private theorem image_add_Icc (a b d : ℕ) : (Icc a b).image (· + d) = Icc (a + d) (b + d) := by
  ext x; simp only [mem_image, mem_Icc]; exact ⟨by rintro ⟨z, hz, rfl⟩; omega, fun hx ↦ ⟨x - d, by
    omega, by omega⟩⟩
private theorem covSig_Ico_Icc {k n : ℕ} (hkn : k ≤ n) : covSig (Ico k n) (Icc k n) = chainSign (n -
  k) := by
  have h0 : covSig (Ico 0 (n - k)) (Icc 0 (n - k)) = chainSign (n - k) := by
    rw [cSign_cov, ← covSig_shift 1 (Ico 0 (n - k)) (Icc 0 (n - k)), image_add_Ico, image_add_Icc];
      rfl
  rw [← h0, ← covSig_shift k (Ico 0 (n - k)) (Icc 0 (n - k)), image_add_Ico, image_add_Icc,
    Nat.zero_add, Nat.sub_add_cancel hkn]
private theorem covSig_ins {k b : ℕ} {V : Finset ℕ} (hkb : k ≤ b) : covSig (Ico k (b + 1)) (insert
  (b + 1) V) = -covSig (Ico k b) ((V.erase b).erase (b + 1)) := by
  unfold covSig; rw [sum_ins hkb, ← sum_neg_distrib]; exact sum_congr rfl fun S _ ↦
    by rw [pow_succ, mul_neg_one]
private theorem covSig_Ico_Ico {k b : ℕ} (hkb : k ≤ b) : covSig (Ico k b) (Ico k b) = -chainSign (b
  - k + 1) := by
  have h1 := covSig_ins (V := Icc k b) hkb; rw [show insert (b + 1) (Icc k b) = Icc k (b + 1)
    by ext x; simp; omega, show ((Icc k b).erase b).erase (b + 1) = Ico k b by ext x; simp,
    covSig_Ico_Icc (by omega), show b + 1 - k = b - k + 1 by omega] at h1; omega
private theorem covSig_Ico_Ioc {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) : covSig (Ico a n) (Ioc a n) =
  -chainSign (n - a + 1) := by
  have hmain : covSig (Ico (a - 1) n) (Icc (a - 1) n) = -covSig (Ico a n) (Ioc a n) := by
    unfold covSig; rw [← sum_neg_distrib, sum_forced (mem_Icc.mpr ⟨le_rfl, by omega⟩) (mem_Ico.mpr
      ⟨le_rfl, by omega⟩) (fun z hz ↦ by have := mem_Ico.mp hz; omega)]; have hB : (Ico (a - 1)
      n).erase (a - 1) = Ico a n := (by ext z; simp; omega); have hV : ((Icc (a - 1) n).erase (a -
      1)).erase (a - 1 + 1) = Ioc a n := (by ext x; simp; omega); rw [hB, hV]; exact sum_congr rfl
      fun S _ ↦ by rw [pow_succ, mul_neg_one]
  rw [covSig_Ico_Icc (by omega), show n - (a - 1) = n - a + 1 by omega] at hmain; omega
private theorem covSig_Ico_Ioo {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : covSig (Ico a b) (Ioo a b) =
  chainSign (b - a + 2) := by
  have h1 := covSig_ins (k := a) (b := b) (V := Ioc a b) (by omega); rw [show insert (b + 1) (Ioc a
    b) = Ioc a (b + 1) by ext x; simp; omega, show ((Ioc a b).erase b).erase (b + 1) = Ioo a b
    by ext x; simp, covSig_Ico_Ioc ha (by omega), show b + 1 - a + 1 = b - a + 2 by omega] at h1;
    omega
private theorem covSig_union {B₁ B₂ V₁ V₂ : Finset ℕ} (hB : Disjoint B₁ B₂) (h12 : ∀ z ∈ B₁, ∀ x ∈
  V₂, z ≠ x ∧ z + 1 ≠ x) (h21 : ∀ z ∈ B₂, ∀ x ∈ V₁, z ≠ x ∧ z + 1 ≠ x) : covSig (B₁ ∪ B₂) (V₁ ∪ V₂)
  = covSig B₁ V₁ * covSig B₂ V₂ := by
  unfold covSig; rw [sum_mul_sum, ← sum_product']; refine sum_bij (fun S _ ↦ (S ∩ B₁, S ∩ B₂)) ?_ ?_
    ?_ ?_
  · intro S hS; rw [mem_covSets] at hS; rw [mem_product, mem_covSets, mem_covSets]; refine
      ⟨⟨inter_subset_right, fun x hx ↦ ?_⟩, ⟨inter_subset_right, fun x hx ↦ ?_⟩⟩
    · obtain ⟨z, hzS, hz⟩ := hS.2 x (mem_union_left _ hx); exact (mem_union.mp (hS.1 hzS)).elim (fun
        hz1 ↦ ⟨z, mem_inter.mpr ⟨hzS, hz1⟩, hz⟩) (fun hz2 ↦
        False.elim (hz.elim (h21 z hz2 x hx).1 (h21 z hz2 x hx).2))
    · obtain ⟨z, hzS, hz⟩ := hS.2 x (mem_union_right _ hx); exact (mem_union.mp (hS.1 hzS)).elim
        (fun hz1 ↦ False.elim (hz.elim (h12 z hz1 x hx).1 (h12 z hz1 x hx).2)) (fun hz2 ↦ ⟨z,
        mem_inter.mpr ⟨hzS, hz2⟩, hz⟩)
  · intro S₁ hS₁ S₂ hS₂ hEq; rw [Prod.mk.injEq] at hEq; rw [← inter_eq_left.mpr (mem_covSets.mp
      hS₁).1, ← inter_eq_left.mpr (mem_covSets.mp hS₂).1, inter_union_distrib_left,
      inter_union_distrib_left, hEq.1, hEq.2]
  · rintro ⟨S₁, S₂⟩ hS; rw [mem_product, mem_covSets, mem_covSets] at hS; refine ⟨S₁ ∪ S₂,
      mem_covSets.mpr ⟨union_subset_union hS.1.1 hS.2.1, fun x hx ↦ ?_⟩, ?_⟩
    · rcases mem_union.mp hx with hx1 | hx2
      · obtain ⟨z, hz, hcov⟩ := hS.1.2 x hx1; exact ⟨z, mem_union_left _ hz, hcov⟩
      · obtain ⟨z, hz, hcov⟩ := hS.2.2 x hx2; exact ⟨z, mem_union_right _ hz, hcov⟩
    · have hd1 := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hS.2.1 hB.symm); have hd2
        := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hS.1.1 hB); rw [Prod.mk.injEq,
        union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr hS.1.1,
        inter_eq_left.mpr hS.2.1, hd1, hd2, union_empty, empty_union]; exact ⟨rfl, rfl⟩
  · intro S hS; have hu : (S ∩ B₁) ∪ (S ∩ B₂) = S := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_covSets.mp hS).1]
    have hd : Disjoint (S ∩ B₁) (S ∩ B₂) := hB.mono inter_subset_right inter_subset_right; have
      hcard := card_union_of_disjoint hd; rw [hu] at hcard; rw [hcard, pow_add]
private theorem covSig_split_Ico {u a n : ℕ} {V₁ V₂ : Finset ℕ} (hua : u ≤ a) (han : a ≤ n) (hV₁ : ∀
  x ∈ V₁, x < a) (hV₂ : ∀ x ∈ V₂, a < x) : covSig (Ico u n) (V₁ ∪ V₂) = covSig (Ico u a) V₁ * covSig
  (Ico a n) V₂ := by
  have hB : Ico u n = Ico u a ∪ Ico a n := (by ext z; simp; omega)
  have hd : Disjoint (Ico u a) (Ico a n) := by
    rw [disjoint_left]; intro z hz1 hz2; simp only [mem_Ico] at hz1 hz2; omega
  rw [hB, covSig_union hd (fun z hz x hx ↦ by have := mem_Ico.mp hz; have := hV₂ x hx; omega) (fun z
    hz x hx ↦ by have := mem_Ico.mp hz; have := hV₁ x hx; omega)]
private theorem mem_mu2InRun {mu2 : Finset ℕ} {k n x : ℕ} (hkn : k ≤ n) : x ∈ mu2InRun mu2 k n ↔ k ≤
  x ∧ x ≤ n ∧ x ∈ mu2 := by
  change x ∈ (List.range' k (n + 1 - k)).filter (· ∈ mu2) ↔ _; simp only [List.mem_filter,
    List.mem_range', decide_eq_true_eq]; exact ⟨fun ⟨⟨i, hi, hEq⟩, hx2⟩ ↦ ⟨by omega, by omega, hx2⟩,
    fun ⟨h1, h2, hx2⟩ ↦ ⟨⟨x - k, by omega, by omega⟩, hx2⟩⟩
private theorem pw_mu2 (mu2 : Finset ℕ) (k n : ℕ) : (mu2InRun mu2 k n).Pairwise (· < ·) :=
  (List.pairwise_lt_range' (s := k) (n := n + 1 - k)).filter _
private theorem covSig_aux (mu2 : Finset ℕ) {n : ℕ} : ∀ (l : List ℕ) (prev : ℕ), 1 ≤ prev → prev ≤ n
  → l.Pairwise (· < ·) → (∀ x, x ∈ l ↔ prev < x ∧ x ≤ n ∧ x ∈ mu2) → covSig (Ico prev n) (Ioc prev n
  \ mu2) = -((sigChainAux prev n l).map chainSign).prod
  | [], prev, hprev, hpn, _, hl => by
    rw [sdiff_eq_left.mpr (disjoint_left.mpr fun x hx hx2 ↦ List.not_mem_nil ((hl x).mpr
      ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2, hx2⟩)), covSig_Ico_Ioc hprev hpn]; simp
  | next :: rest, prev, hprev, _, hpw, hl => by
    have hnext : prev < next ∧ next ≤ n ∧ next ∈ mu2 := (hl next).mp List.mem_cons_self;
      rw [List.pairwise_cons] at hpw
    have hnone : ∀ x, prev < x → x < next → x ∉ mu2 := fun x h1 h2 hx2 ↦ by
      rcases List.mem_cons.mp ((hl x).mpr ⟨h1, by omega, hx2⟩) with rfl | hx
      exacts [by omega, by have := hpw.1 x hx; omega]
    have hV : Ioc prev n \ mu2 = Ioo prev next ∪ (Ioc next n \ mu2) := by
      ext x; have := hnone x; have : x ∉ mu2 → x ≠ next := fun h1 h2 ↦ h1 (h2 ▸ hnext.2.2)
      by_cases hx2 : x ∈ mu2 <;> simp [hx2] at * <;> omega
    rw [hV, covSig_split_Ico (by omega) hnext.2.1 (fun x hx ↦ (mem_Ioo.mp hx).2) (fun x hx ↦
      (mem_Ioc.mp (mem_sdiff.mp hx).1).1), covSig_Ico_Ioo hprev hnext.1,
      covSig_aux mu2 rest next (by omega) hnext.2.1 hpw.2]
    · simp
    · exact fun x ↦ ⟨fun hx ↦ ⟨hpw.1 x hx, ((hl x).mp (List.mem_cons_of_mem _ hx)).2⟩, fun ⟨h1, h2,
        h3⟩ ↦ (List.mem_cons.mp ((hl x).mpr ⟨by omega, h2, h3⟩)).resolve_left (by omega)⟩
private theorem covSig_list (mu2 : Finset ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : covSig (Ico k n)
  (Icc k n \ mu2) = ((sigChainList k n (mu2InRun mu2 k n)).map chainSign).prod := by
  have hmem : ∀ x, x ∈ mu2InRun mu2 k n ↔ k ≤ x ∧ x ≤ n ∧ x ∈ mu2 := fun _ ↦ mem_mu2InRun hkn; have
  hpw := pw_mu2 mu2 k n; rcases hrun : mu2InRun mu2 k n with _ | ⟨a1, rest⟩
  · rw [sdiff_eq_left.mpr (disjoint_left.mpr fun x hx hx2 ↦ List.not_mem_nil (hrun ▸ (hmem x).mpr
      ⟨(mem_Icc.mp hx).1, (mem_Icc.mp hx).2, hx2⟩)), covSig_Ico_Icc hkn]; simp
  · rw [hrun] at hmem hpw; have ha1 : k ≤ a1 ∧ a1 ≤ n ∧ a1 ∈ mu2 := (hmem a1).mp List.mem_cons_self;
      rw [List.pairwise_cons] at hpw; have hnone : ∀ x, k ≤ x → x < a1 → x ∉ mu2 := fun x h1 h2 hx2
      ↦
    by
      rcases List.mem_cons.mp ((hmem x).mpr ⟨h1, by omega, hx2⟩) with rfl | hx
      exacts [by omega, by have := hpw.1 x hx; omega]
    have hV : Icc k n \ mu2 = Ico k a1 ∪ (Ioc a1 n \ mu2) := by
      ext x; have := hnone x; have : x ∉ mu2 → x ≠ a1 := fun h1 h2 ↦ h1 (h2 ▸ ha1.2.2)
      by_cases hx2 : x ∈ mu2 <;> simp [hx2] at * <;> omega
    rw [hV, covSig_split_Ico ha1.1 ha1.2.1 (fun x hx ↦ (mem_Ico.mp hx).2) (fun x hx ↦
      (mem_Ioc.mp (mem_sdiff.mp hx).1).1), covSig_Ico_Ico ha1.1, covSig_aux
      mu2 rest a1 (by omega) ha1.2.1 hpw.2]
    · simp
    · exact fun x ↦ ⟨fun hx ↦ ⟨hpw.1 x hx, ((hmem x).mp (List.mem_cons_of_mem _ hx)).2⟩, fun ⟨h1,
        h2, h3⟩ ↦ (List.mem_cons.mp ((hmem x).mpr ⟨by omega, h2, h3⟩)).resolve_left (by omega)⟩
/-- **Single-component factorization (`Proposition 2.11, \label{newprop}`, `main.tex:220-245`)**. -/
theorem graphSignature_component {k n : ℕ} {mu2 : Finset ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hsub : mu2 ⊆
  Icc k n) : graphSignature (partitionGraph (Icc k n) mu2) = (-1 : ℤ) ^ mu2.card * ((sigChainList k
  n (mu2InRun mu2 k n)).map chainSign).prod := by
  rw [sig_pGraph hsub, bkStarts_Icc, covSig_list mu2 hk hkn]
/-- **Proposition 2.11 (`\label{newprop}`, `main.tex:220-226`)**: formula for `μ₁ = {1, …, n}`. -/
theorem graphSignature_Icc_one {n : ℕ} {mu2 : Finset ℕ} (hn : 1 ≤ n) (hsub : mu2 ⊆ Icc 1 n) {a1 : ℕ}
  {rest : List ℕ} (hmu2 : mu2InRun mu2 1 n = a1 :: rest) : graphSignature (partitionGraph (Icc 1 n)
  mu2) = (-1 : ℤ) ^ mu2.card * (chainSign a1 * ((sigChainAux a1 n rest).map chainSign).prod) := by
  have ha1 : 1 ≤ a1 := ((mem_mu2InRun hn).mp (hmu2 ▸ List.mem_cons_self)).1;
    rw [graphSignature_component le_rfl hn hsub, hmu2, sigChainList_cons, Nat.sub_add_cancel ha1,
    List.map_cons, List.prod_cons]
private theorem chainSign_mem_set (n : ℕ) : chainSign n ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases eq_or_ne n 0 with rfl | hne
  exacts [by simp, by rw [chainSign_eq_ite n (by omega)]; split_ifs <;> simp]
private theorem prod_mem_set : ∀ (l : List ℤ), (∀ x ∈ l, x ∈ ({-1, 0, 1} : Set ℤ)) → l.prod ∈ ({-1,
  0, 1} : Set ℤ)
  | [], _ => by simp | x :: xs, h => by
    rw [List.prod_cons]; have hx := h x List.mem_cons_self; have hxs := prod_mem_set xs (fun y hy ↦
      h y (List.mem_cons_of_mem _ hy)); simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      at hx hxs ⊢; rcases hx with rfl | rfl | rfl <;> rcases hxs with h1 | h1 | h1 <;> simp [h1]
private theorem pow_mem_set (m : ℕ) : (-1 : ℤ) ^ m ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]
/-- **Proposition 2.11 (`\label{newprop}`, `main.tex:227`)**: Component signatures in `{-1,0,1}`. -/
theorem graphSignature_component_mem_set {k n : ℕ} {mu2 : Finset ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hsub
  : mu2 ⊆ Icc k n) : graphSignature (partitionGraph (Icc k n) mu2) ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [graphSignature_component hk hkn hsub]; have h1 := pow_mem_set mu2.card; have h2 :
    ((sigChainList k n (mu2InRun mu2 k n)).map chainSign).prod ∈ ({-1, 0, 1} : Set ℤ) :=
    prod_mem_set _ fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; exact chainSign_mem_set m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 ⊢; rcases h1 with h1 | h1 | h1 <;>
  rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
/-- **Example 2.12 (`main.tex:247-248`)**: Neighborly pair `λ = ((1,2,3,4,5,6,7), (3,6,7))`. -/
@[expose]
def example2_12Pair : NeighborlyPair := ⟨{1, 2, 3, 4, 5, 6, 7}, {3, 6, 7}, by decide, by decide, by
  decide⟩
/-- **Example 2.12 (`main.tex:247-248`)**: `signature(G_λ) = (-1)^3 B_3 B_5 B_3 B_1 = 0`. -/
theorem example2_12_signature : example2_12Pair.signature = (-1 : ℤ) ^ 3 * chainSign 3 * chainSign 5
  * chainSign 3 * chainSign 1 ∧ example2_12Pair.signature = 0 := by
  have hsig : example2_12Pair.signature = (-1 : ℤ) ^ 3 * chainSign 3 * chainSign 5 * chainSign 3 *
    chainSign 1 := by
    rw [NeighborlyPair.signature_def, show example2_12Pair.mu1 = Icc 1 7 by decide,
      graphSignature_component (by decide) (by decide) (by decide), show mu2InRun
      example2_12Pair.mu2 1 7 = [3, 6, 7] by decide, show example2_12Pair.mu2.card = 3 by decide];
      simp
  exact ⟨hsig, by rw [hsig, chainSign_three]; ring⟩
/-! ## §2.5 Multi-Component Factorization, Theorem 2.16, Remark 2.17, and Section 3 Goal (2) -/
private def runUnion (k cur : ℕ) (xs : List ℕ) : Finset ℕ := Icc k cur ∪ xs.toFinset
private theorem extRun_nil (k cur : ℕ) : extendRun k cur [] = [(k, cur)] := rfl
private theorem extRun_cons (k cur x : ℕ) (xs : List ℕ) : extendRun k cur (x :: xs) =
  if x = cur + 1 then extendRun k x xs else (k, cur) :: extendRun x x xs := rfl
private theorem runs_nil : runsOfSorted [] = [] := rfl
private theorem sigList_def (mu1 mu2 : Finset ℕ) : sigList mu1 mu2 =
  (runsOf mu1).flatMap fun c ↦ sigChainList c.1 c.2 (mu2InRun mu2 c.1 c.2) := rfl
private theorem count1_def (mu1 mu2 : Finset ℕ) : countOneModThree mu1 mu2 =
  (sigList mu1 mu2).countP fun x ↦ x % 3 == 1 := rfl
private theorem runUnion_ge {k cur : ℕ} {xs : List ℕ} (hk : k ≤ cur) (hgt : ∀ y ∈ xs, cur < y) {z :
  ℕ} (hz : z ∈ runUnion k cur xs) : k ≤ z := (mem_union.mp hz).elim (fun hz1 ↦
  (mem_Icc.mp hz1).1) (fun hz2 ↦ by have := hgt z (List.mem_toFinset.mp hz2); omega)
private theorem extendRun_spec (mu2 : Finset ℕ) : ∀ (xs : List ℕ) (k cur : ℕ), 1 ≤ k → k ≤ cur →
  xs.Pairwise (· < ·) → (∀ y ∈ xs, cur < y) → covSig (bkStarts (runUnion k cur xs)) (runUnion k cur
  xs \ mu2) = (((extendRun k cur xs).flatMap fun c ↦
          sigChainList c.1 c.2 (mu2InRun mu2 c.1 c.2)).map chainSign).prod ∧
      (∀ c ∈ extendRun k cur xs, 1 ≤ c.1 ∧ c.1 ≤ c.2 ∧ Icc c.1 c.2 ⊆ runUnion k cur xs ∧ (k < c.1 →
        c.1 - 1 ∉ runUnion k cur xs) ∧ c.2 + 1 ∉ runUnion k cur xs) ∧
      (∀ z ∈ runUnion k cur xs, ∃ c ∈ extendRun k cur xs, z ∈ Icc c.1 c.2)
  | [], k, cur, hk, hkc, _, _ => by
    have hru : runUnion k cur [] = Icc k cur := by simp [runUnion]
    refine ⟨?_, ?_, fun z hz ↦ ⟨(k, cur), by simp [extRun_nil], hru ▸ hz⟩⟩
    · simp only [hru, bkStarts_Icc, extRun_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]; exact covSig_list mu2 hk hkc
    · intro c hc; simp only [extRun_nil, List.mem_singleton] at hc; subst hc; rw [hru]; exact ⟨hk,
        hkc, Finset.Subset.refl _, fun h ↦ by omega, by rw [mem_Icc]; omega⟩
  | x :: xs, k, cur, hk, hkc, hpw, hgt => by
    rw [List.pairwise_cons] at hpw; have hcurx : cur < x := hgt x List.mem_cons_self
    by_cases hstep : x = cur + 1
    · subst hstep; have hru : runUnion k cur ((cur + 1) :: xs) = runUnion k (cur + 1) xs := by
        ext z; by_cases hzs : z ∈ xs <;> simp [runUnion, mem_Icc, hzs]; omega
      rw [hru]; simp only [extRun_cons, ↓reduceIte]; exact
        extendRun_spec mu2 xs k (cur + 1) hk (by omega) hpw.2 hpw.1
    · have hgap : cur + 1 < x := by omega
      have hru : runUnion k cur (x :: xs) = Icc k cur ∪
      runUnion x x xs := by ext z; by_cases hzs : z ∈ xs <;> simp [runUnion, hzs]
      have hge : ∀ {z}, z ∈ runUnion x x xs → x ≤ z := fun hz ↦ runUnion_ge le_rfl hpw.1 hz
      have hB : bkStarts (Icc k cur ∪ runUnion x x xs) = Ico k cur ∪ bkStarts (runUnion x x xs) :=
        by
        ext z; have := @hge z; have := @hge (z + 1)
        by_cases h1 : z ∈ runUnion x x xs <;> by_cases h2 : z + 1 ∈ runUnion x x xs <;> simp [h1,
          h2] at * <;> omega
      have hd : Disjoint (Ico k cur) (bkStarts (runUnion x x xs)) := by
        rw [disjoint_left]; intro z hz1 hz2; have := mem_Ico.mp hz1; have := hge (mem_bkStarts.mp
          hz2).1; omega
      have hV : (Icc k cur ∪ runUnion x x xs) \ mu2 = (Icc k cur \ mu2) ∪ (runUnion x x xs \ mu2) :=
        union_sdiff_distrib _ _ _; have ih := extendRun_spec mu2 xs x x (by omega) le_rfl hpw.2
        hpw.1; simp only [extRun_cons, hstep, ↓reduceIte]; refine ⟨?_, ?_, ?_⟩
      · rw [hru, hB, hV, covSig_union hd (fun z hz y hy ↦ by
            have := mem_Ico.mp hz; have := hge (mem_sdiff.mp hy).1; omega)
          (fun z hz y hy ↦ by
            have := hge (mem_bkStarts.mp hz).1; have := mem_Icc.mp (mem_sdiff.mp hy).1; omega),
          covSig_list mu2 hk hkc, ih.1, List.flatMap_cons, List.map_append,
          List.prod_append]
      · intro c hc; rw [hru]; rcases List.mem_cons.mp hc with rfl | hc'
        · refine ⟨hk, hkc, subset_union_left, fun h ↦ by omega, fun h ↦ ?_⟩; exact (mem_union.mp
          h).elim (fun h1 ↦ by have := mem_Icc.mp h1; omega) (fun h2 ↦
            by have := hge h2; omega)
        · obtain ⟨h1, h2, h3, h4, h5⟩ := ih.2.1 c hc'; have hc1 : x ≤ c.1 := hge (h3 (mem_Icc.mpr
            ⟨le_rfl, h2⟩)); refine ⟨h1, h2, Finset.Subset.trans h3 subset_union_right, fun _ hmem ↦
            ?_, fun hmem ↦ ?_⟩
          · exact (mem_union.mp hmem).elim (fun hL ↦ by have := mem_Icc.mp hL; omega) (fun hR ↦ by
              have := hge hR; exact h4 (by omega) hR)
          · exact (mem_union.mp hmem).elim (fun hL ↦ by have := mem_Icc.mp hL; omega) h5
      · intro z hz; rw [hru] at hz; rcases mem_union.mp hz with hz1 | hz2
        · exact ⟨(k, cur), List.mem_cons_self, hz1⟩
        · obtain ⟨c, hc, hzc⟩ := ih.2.2 z hz2; exact ⟨c, List.mem_cons_of_mem _ hc, hzc⟩
private theorem runsOf_spec {mu1 : Finset ℕ} (mu2 : Finset ℕ) (hpos : ∀ x ∈ mu1, 0 < x) : covSig
  (bkStarts mu1) (mu1 \ mu2) = ((sigList mu1 mu2).map chainSign).prod ∧ (∀ c ∈ runsOf mu1, 1 ≤ c.1 ∧
  c.1 ≤ c.2 ∧ Icc c.1 c.2 ⊆ mu1 ∧ c.1 - 1 ∉ mu1 ∧ c.2 + 1 ∉ mu1) ∧ (∀ z ∈ mu1, ∃ c ∈ runsOf mu1, z ∈
  Icc c.1 c.2) := by
  have hpw : (sortedList mu1).Pairwise (· < ·) := List.pairwise_lt_range.filter _; have htoFinset :
    (sortedList mu1).toFinset = mu1 := (by ext z; simp)
  rw [runsOf_def, sigList_def, runsOf_def]; rcases hsort : sortedList mu1 with _ | ⟨x, xs⟩
  · have hempty : mu1 = ∅ := (by rw [← htoFinset, hsort]; rfl); subst hempty; have hcov : covSets
      (bkStarts ∅) ∅ = {∅} := (by decide); exact ⟨by simp [covSig, hcov, runs_nil], by
      simp [runs_nil], by simp⟩
  · rw [hsort] at hpw htoFinset; rw [List.pairwise_cons] at hpw; have hru : runUnion x x xs = mu1 :=
      by
      rw [← htoFinset]; ext z; by_cases hzs : z ∈ xs <;> simp [runUnion, hzs]
    have hx_pos : 1 ≤ x := hpos x (by rw [← mem_sortedList, hsort]; exact List.mem_cons_self)
    have hspec := extendRun_spec mu2 xs x x hx_pos le_rfl hpw.2 hpw.1; rw [hru] at hspec; refine
      ⟨hspec.1, fun c hc ↦ ?_, hspec.2.2⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hspec.2.1 c hc; refine ⟨h1, h2, h3, fun hmem ↦ ?_, h5⟩
    have hc1 := runUnion_ge le_rfl hpw.1 ((hru.symm ▸ h3) (mem_Icc.mpr ⟨le_rfl, h2⟩)); have hm :=
      runUnion_ge le_rfl hpw.1 (hru.symm ▸ hmem); exact h4 (by omega) hmem
/-- **General signature factorization (`Proposition 2.11 & Theorem 2.16, main.tex:220-306`)**. -/
theorem NeighborlyPair.signature_eq_prod_chainSign (p : NeighborlyPair) : p.signature = (-1 : ℤ) ^
  p.mu2.card * ((sigList p.mu1 p.mu2).map chainSign).prod := by
  rw [NeighborlyPair.signature_def, sig_pGraph p.mu2_subset, (runsOf_spec p.mu2 p.pos_mu1).1]
private theorem pos_aux {prev n : ℕ} : ∀ (rest : List ℕ) {x : ℕ}, x ∈ sigChainAux prev n rest → 1 ≤
  x
  | [], x, hx => by simp only [sigChainAux, List.mem_singleton] at hx; omega
  | next :: rest, x, hx => (List.mem_cons.mp hx).elim (by omega) (pos_aux rest)
private theorem pos_sigList (p : NeighborlyPair) {x : ℕ} (hx : x ∈ sigList p.mu1 p.mu2) : 1 ≤ x :=
  by
  simp only [sigList_def, List.mem_flatMap] at hx; rcases hx with ⟨⟨c1, c2⟩, hc, hxc⟩
  obtain ⟨_, h12, hsub, hprev, hnext⟩ := (runsOf_spec p.mu2 p.pos_mu1).2.1 (c1, c2) hc
  rcases hrun : mu2InRun p.mu2 c1 c2 with _ | ⟨a1, rest⟩
  · rw [hrun, sigChainList_nil, List.mem_singleton] at hxc; subst hxc; by_cases hEq : c1 = c2
    · subst hEq; have hc1_mu2 : c1 ∈ p.mu2 := p.singleton_mem_mu2 c1 (hsub (mem_Icc.mpr ⟨le_rfl,
        le_rfl⟩)) hprev hnext; have hmem : c1 ∈ mu2InRun p.mu2 c1 c1 := (mem_mu2InRun le_rfl).mpr
        ⟨le_rfl, le_rfl, hc1_mu2⟩; rw [hrun] at hmem; cases hmem
    · omega
  · rw [hrun, sigChainList_cons, List.mem_cons] at hxc; exact hxc.elim (by omega) (pos_aux rest)
private theorem prod_mod : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → (∀ x ∈ l, x % 3 ≠ 0) → (l.map
  chainSign).prod = (-1 : ℤ) ^ (l.countP fun x ↦ x % 3 == 1)
  | [], _, _ => by simp | x :: xs, hpos, hmod => by
    rw [List.map_cons, List.prod_cons, List.countP_cons, prod_mod xs (fun y hy ↦ hpos y
      (List.mem_cons_of_mem _ hy)) (fun y hy ↦ hmod y (List.mem_cons_of_mem _ hy)),
      chainSign_eq_ite x (hpos x List.mem_cons_self)]; have hne : x % 3 ≠ 0 :=
      hmod x List.mem_cons_self; rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h1 | h2
    exacts [by simp [h1, pow_add, mul_comm], by simp [h2]]
/-- **Theorem 2.16 (`\label{mainsig}`, `main.tex:296-300`)**: `signature = 0 ↔ ∃ x ∈ SIG, 3 ∣ x`. -/
theorem NeighborlyPair.signature_eq_zero_iff (p : NeighborlyPair) : p.signature = 0 ↔ ∃ x ∈
  sigMultiset p.mu1 p.mu2, x % 3 = 0 := by
  rw [p.signature_eq_prod_chainSign, mul_eq_zero, or_iff_right (pow_ne_zero p.mu2.card (by decide :
    (-1 : ℤ) ≠ 0)), List.prod_eq_zero_iff, List.mem_map]; simp only [sigMultiset_def,
    Multiset.mem_coe]; refine ⟨fun ⟨x, hx, h0⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hmod⟩ ↦ ⟨x, hx,
    chainSign_of_mod_three_eq_zero hmod⟩⟩
  rw [chainSign_eq_ite x (pos_sigList p hx)] at h0; split_ifs at h0 <;> omega
/-- **Theorem 2.16 & Definition 3.1 (`main.tex:296-322`)**: `signature(G_p) ≠ 0 ↔ IsAdmissible`. -/
theorem NeighborlyPair.signature_ne_zero_iff (p : NeighborlyPair) : p.signature ≠ 0 ↔ p.IsAdmissible
  := by rw [Ne, p.signature_eq_zero_iff, NeighborlyPair.isAdmissible_iff]; simp [sigMultiset_def]
/-- **Theorem 2.16 (`\label{mainsig}`, `main.tex:300-306`)**: `signature(G_p) = sign(p)`. -/
theorem NeighborlyPair.signature_eq_sign_of_isAdmissible {p : NeighborlyPair} (h : p.IsAdmissible) :
  p.signature = p.sign := by
  rw [p.signature_eq_prod_chainSign, prod_mod (sigList p.mu1 p.mu2) (fun x hx ↦
    pos_sigList p hx) h, NeighborlyPair.sign_def, count1_def, pow_add, mul_comm]
/-- If `p` is not admissible, then `signature(G_p) = 0`. -/
theorem NeighborlyPair.signature_eq_zero_of_not_isAdmissible {p : NeighborlyPair} (h : ¬
  p.IsAdmissible) : p.signature = 0 := not_imp_comm.mp p.signature_ne_zero_iff.mp h
/-- **Theorem 2.16 (`main.tex:294, 314`)**: Every neighborly signature lies in `{-1, 0, 1}`. -/
theorem NeighborlyPair.signature_mem_set (p : NeighborlyPair) : p.signature ∈ ({-1, 0, 1} : Set ℤ)
  := by
  if h : p.IsAdmissible then
    rw [p.signature_eq_sign_of_isAdmissible h, NeighborlyPair.sign_def]; exact pow_mem_set _
  else rw [p.signature_eq_zero_of_not_isAdmissible h]; simp
private theorem three_mem_aux {n a : ℕ} : ∀ (rest : List ℕ) (prev : ℕ), (prev :: rest).Pairwise (· <
  ·) → a ∈ prev :: rest → a + 1 ∈ prev :: rest → 3 ∈ sigChainAux prev n rest
  | [], prev, _, ha, ha1 => by simp only [List.mem_singleton] at ha ha1; omega
  | next :: rest', prev, hpw, ha, ha1 => by
    rw [List.pairwise_cons] at hpw; have hna1 : a + 1 ≠ prev := by
      rintro rfl; rcases List.mem_cons.mp ha with h1 | h2
      exacts [by omega, by have := hpw.1 a h2; omega]
    have ha1_rest : a + 1 ∈ next :: rest' := (List.mem_cons.mp ha1).resolve_left hna1;
      rcases List.mem_cons.mp ha with rfl | ha_rest
    · rcases List.mem_cons.mp ha1_rest with h1 | h2
      · rw [show next = a + 1 by omega]; simp
      · have := (List.pairwise_cons.mp hpw.2).1 (a + 1) h2; have := hpw.1 next List.mem_cons_self
        omega
    · exact List.mem_cons_of_mem _ (three_mem_aux rest' next hpw.2 ha_rest ha1_rest)
/-- **Remark 2.17 (`main.tex:308-310`)**: For admissible `p = (μ₁, μ₂)`, `a ∈ μ₂ → a + 1 ∉ μ₂`. -/
theorem NeighborlyPair.not_mem_mu2_succ_of_isAdmissible {p : NeighborlyPair} (h : p.IsAdmissible) {a
  : ℕ} (ha : a ∈ p.mu2) : a + 1 ∉ p.mu2 := by
  intro ha1; obtain ⟨c, hc, hac⟩ := (runsOf_spec p.mu2 p.pos_mu1).2.2 a (p.mu2_subset ha);
    obtain ⟨_, h12, _, _, hnext⟩ := (runsOf_spec p.mu2 p.pos_mu1).2.1 c hc; rw [mem_Icc] at hac;
    have hac2 : a + 1 ≤ c.2 := if hEq : a = c.2 then False.elim (hnext (hEq ▸ p.mu2_subset ha1))
    else by omega
  have ha_run : a ∈ mu2InRun p.mu2 c.1 c.2 := (mem_mu2InRun h12).mpr ⟨hac.1, hac.2, ha⟩; have
    ha1_run : a + 1 ∈ mu2InRun p.mu2 c.1 c.2 := (mem_mu2InRun h12).mpr ⟨by omega, hac2, ha1⟩; have
    hpw := pw_mu2 p.mu2 c.1 c.2; rcases hrun : mu2InRun p.mu2 c.1 c.2 with _ | ⟨x, rest⟩
  · rw [hrun] at ha_run; cases ha_run
  · rw [hrun] at ha_run ha1_run hpw; have h3 : 3 ∈ sigList p.mu1 p.mu2 := by
      rw [sigList_def, List.mem_flatMap]; refine ⟨c, hc, ?_⟩; rw [hrun, sigChainList_cons]; exact
        List.mem_cons_of_mem _ (three_mem_aux rest x hpw ha_run ha1_run)
    exact h 3 h3 rfl
/-- **Remark 2.17 (`main.tex:308-310`)**: `signature(G_p) ≠ 0 → a ∈ μ₂ → a + 1 ∉ μ₂`. -/
theorem NeighborlyPair.not_mem_mu2_succ_of_signature_ne_zero {p : NeighborlyPair} (h : p.signature ≠
  0) {a : ℕ} (ha : a ∈ p.mu2) : a + 1 ∉ p.mu2 := p.not_mem_mu2_succ_of_isAdmissible
  (p.signature_ne_zero_iff.mp h) ha
/-! ## §3 Goal (2) Reduction from All Neighborly Partitions to Admissible Partitions -/
private theorem sum_sig_filter (S : Finset NeighborlyPair) : ∑ p ∈ S, p.signature = ∑ p ∈ S.filter
  NeighborlyPair.IsAdmissible, p.sign := by
  rw [sum_filter]; refine sum_congr rfl fun p _ ↦ ?_
  split_ifs with h
  exacts [p.signature_eq_sign_of_isAdmissible h, p.signature_eq_zero_of_not_isAdmissible h]
/-- **Section 3 Goal (2) reduction (`main.tex:314-317, 340`)** at fixed weight `N`. -/
theorem sum_signature_neighborlyOfWeight (N : ℕ) : ∑ p ∈ neighborlyOfWeight N, p.signature = ∑ p ∈
  admNeighborlyOfWeight N, p.sign := sum_sig_filter (neighborlyOfWeight N)
/-- **Section 3 Goal (2) reduction (`main.tex:314-317, 370-375`)** at fixed `(n, N)`. -/
theorem sum_signature_neighborlyWithPartsAndWeight (n N : ℕ) : ∑ p ∈ neighborlyWithPartsAndWeight n
  N, p.signature = ∑ p ∈ admNeighborlyWithParts n N, p.sign := by
  rw [sum_sig_filter]; congr 1; ext p; simp only [mem_admNeighborlyWithParts, mem_filter,
    mem_neighborlyWithPartsAndWeight]; tauto

end Papers.arxiv_2307_06786

end
