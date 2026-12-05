module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.FirstBacktrack
public import TauCeti.Combinatorics.NoncrossingPartition.Basic

import Mathlib.Tactic.Linarith

/-!
# Pair Contraction and Noncrossingness of Induced Edge Partitions

Contraction of an adjacent matched pair `{i, i + 1}` in a cyclic strip $^*$-test hypergraph,
preservation of the contributing-partition condition under contraction, and proof that the induced
edge partition of every contributing partition is a noncrossing pairing (`\label{LoomLemma}`,
part 1).

## Main declarations

- `skipPairEmb`, `exists_skipPairEmb_eq`: order embedding skipping positions `i` and `i + 1`.
- `contractPerm`, `contractAdj`, `contractEdgePartition`: contracted strip labels and pulled-back
  edge partition.
- `contractVertMap`, `contractVertPart`, `wrapColIdx`: contracted vertex partition.
- `contract_entryTuple_correspondence`, `contract_entryTuple_eq_iff`,
  `contract_isContributingPartition`, `firstBacktrack_col_props`.
- `isNoncrossing_inducedEdgePartition`: the induced dependence-class partition of a contributing
  partition is noncrossing.

## Source correspondence

Formalizes the inductive contraction step and noncrossingness part of Lemma `\label{LoomLemma}`
(Figure `\ref{fig_4_Conclu}`) in Section 5.4 of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2307_11439

section PairContraction

/-- Order embedding `Fin m ↪o Fin (m + 2)` skipping positions `i` and `i + 1`. -/
def skipPairEmb {m : ℕ} (i : ℕ) : Fin m ↪o Fin (m + 2) :=
  OrderEmbedding.ofStrictMono
    (fun x ↦ if hx : x.val < i then ⟨x.val, by omega⟩ else ⟨x.val + 2, by omega⟩)
    (fun x y hxy ↦ by simp only [Fin.lt_def] at hxy ⊢; split_ifs <;> simp only [] <;> omega)

@[simp] theorem skipPairEmb_val {m : ℕ} (i : ℕ) (x : Fin m) :
    (skipPairEmb i x).val = if x.val < i then x.val else x.val + 2 := by
  change (if hx : x.val < i then (⟨x.val, by omega⟩ : Fin (m + 2)) else ⟨x.val + 2, by omega⟩).val
    = _
  split_ifs <;> rfl

theorem skipPairEmb_ne_pair {m : ℕ} (i : ℕ) (x : Fin m) :
    (skipPairEmb i x).val ≠ i ∧ (skipPairEmb i x).val ≠ i + 1 := by
  rw [skipPairEmb_val]; split_ifs <;> omega

theorem exists_skipPairEmb_eq {m : ℕ} (i : ℕ) (hi : i + 1 < m + 2) {u : Fin (m + 2)}
    (hu : u.val ≠ i ∧ u.val ≠ i + 1) : ∃ x : Fin m, skipPairEmb i x = u := by
  by_cases hlt : u.val < i
  · exact ⟨⟨u.val, by omega⟩, Fin.ext (by rw [skipPairEmb_val]; simp [hlt])⟩
  · exact ⟨⟨u.val - 2, by have := u.isLt; omega⟩,
      Fin.ext (by rw [skipPairEmb_val]; simp [show ¬ (u.val - 2 < i) by omega]; omega)⟩

/-- Permutation sequence after contracting `{i, i + 1}` with twist $\eta \in \mathfrak{S}_k$
(`\label{LoomLemma}`, Figure `\ref{fig_4_Conclu}`). -/
def contractPerm {k m : ℕ} (σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k)))
    (ε : Fin (m + 2) → Bool) (i : ℕ) (η : Equiv.Perm (Fin k)) :
    Fin m → Equiv.Perm (Fin (2 * k)) := fun x ↦
  let e := skipPairEmb i x
  if x.val = (if i = 0 then m - 1 else i - 1) then
    (if ε e then permGluing η⁻¹ 1 else permGluing 1 η⁻¹) * σ e
  else σ e

theorem contractPerm_def {k m : ℕ} (σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k)))
    (ε : Fin (m + 2) → Bool) (i : ℕ) (η : Equiv.Perm (Fin k)) (x : Fin m) :
    contractPerm σ ε i η x =
      let e := skipPairEmb i x
      if x.val = (if i = 0 then m - 1 else i - 1) then
        (if ε e then permGluing η⁻¹ 1 else permGluing 1 η⁻¹) * σ e
      else σ e := by
  rw [contractPerm]

/-- Adjoint-flag sequence after removing `{i, i + 1}`. -/
def contractAdj {m : ℕ} (ε : Fin (m + 2) → Bool) (i : ℕ) : Fin m → Bool :=
  fun x ↦ ε (skipPairEmb i x)

@[simp] theorem contractAdj_apply {m : ℕ} (ε : Fin (m + 2) → Bool) (i : ℕ) (x : Fin m) :
    contractAdj ε i x = ε (skipPairEmb i x) := by
  rw [contractAdj]

/-- Pullback of a partition `ξ` of `Fin (m + 2)` along `skipPairEmb i`. -/
def contractEdgePartition {m : ℕ} (ξ : Finpartition (Finset.univ : Finset (Fin (m + 2))))
    (i : ℕ) : Finpartition (Finset.univ : Finset (Fin m)) :=
  kerPart (fun x : Fin m ↦ ξ.part (skipPairEmb i x))

@[simp] theorem mem_part_contractEdgePartition_iff {m : ℕ}
    (ξ : Finpartition (Finset.univ : Finset (Fin (m + 2)))) (i : ℕ) (x y : Fin m) :
    y ∈ (contractEdgePartition ξ i).part x ↔ skipPairEmb i y ∈ ξ.part (skipPairEmb i x) := by
  rw [contractEdgePartition, mem_part_kerPart_iff, eq_comm,
    ← ξ.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]

theorem image_part_contractEdgePartition {m : ℕ}
    (ξ : Finpartition (Finset.univ : Finset (Fin (m + 2)))) (i : ℕ) (hi : i + 1 < m + 2)
    (hB : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) ∈ ξ.parts) (x : Fin m) :
    ((contractEdgePartition ξ i).part x).image (skipPairEmb i) = ξ.part (skipPairEmb i x) := by
  ext e; simp only [Finset.mem_image, mem_part_contractEdgePartition_iff]
  refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun he ↦ ?_⟩
  have hne : e ∉ ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) :=
    Finset.disjoint_left.1 (ξ.disjoint (ξ.part_mem.2 (mem_univ _)) hB fun heq ↦ by
      have hxB := heq ▸ ξ.mem_part_self.2 (mem_univ (skipPairEmb i x))
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxB
      have := skipPairEmb_ne_pair i x; omega) he
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hne
  obtain ⟨y, hy⟩ := exists_skipPairEmb_eq i hi hne; exact ⟨y, by rwa [hy], hy⟩

theorem pair_part_of_isPairing {m : ℕ}
    {ξ : Finpartition (Finset.univ : Finset (Fin (m + 2)))} (hpair : ξ.IsPairing)
    {u v : Fin (m + 2)} (hne : u ≠ v) (huv : v ∈ ξ.part u) :
    ξ.part u = {u, v} ∧ ({u, v} : Finset (Fin (m + 2))) ∈ ξ.parts := by
  have h : ξ.part u = {u, v} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [ξ.mem_part_self.2 (mem_univ _), huv])
    (by rw [Finset.card_pair hne, Finpartition.isPairing_iff_part.1 hpair u (mem_univ _)])).symm
  exact ⟨h, h ▸ ξ.part_mem.2 (mem_univ u)⟩

/-- Vertex injection from contracted columns `Fin k × Fin m` into `Fin k × Fin (m + 2)`. -/
def contractVertMap (k m i : ℕ) : Fin k × Fin m → Fin k × Fin (m + 2) :=
  fun p ↦ (p.1, skipPairEmb i p.2)

theorem contractVertMap_apply (k m i : ℕ) (p : Fin k × Fin m) :
    contractVertMap k m i p = (p.1, skipPairEmb i p.2) := by rw [contractVertMap]

/-- Pullback of a vertex partition `π` along `contractVertMap k m i`. -/
def contractVertPart {k m : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2)))) (i : ℕ) :
    Finpartition (Finset.univ : Finset (Fin k × Fin m)) :=
  kerPart (fun p : Fin k × Fin m ↦ π.part (contractVertMap k m i p))

theorem mem_part_contractVertPart_iff {k m : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2)))) (i : ℕ) (p q : Fin k × Fin m) :
    q ∈ (contractVertPart π i).part p ↔
      π.part (contractVertMap k m i p) = π.part (contractVertMap k m i q) := by
  rw [contractVertPart, mem_part_kerPart_iff]

/-- Contracted column index representing column `(i + 2) mod (m + 2)` in `Fin m`. -/
def wrapColIdx {m : ℕ} [NeZero m] (i : ℕ) (hi : i + 1 < m + 2) : Fin m :=
  ⟨if i = m then 0 else i, by have := NeZero.pos m; split_ifs <;> omega⟩

theorem skipPairEmb_wrapColIdx {m : ℕ} [NeZero m] (i : ℕ) (hi : i + 1 < m + 2) :
    skipPairEmb i (wrapColIdx i hi) = ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
  apply Fin.ext; rw [skipPairEmb_val, wrapColIdx]
  by_cases him : i = m
  · simp [him, show (m + 2) % (m + 2) = 0 from Nat.mod_self _, NeZero.pos m]
  · simp [him, Nat.mod_eq_of_lt (show i + 2 < m + 2 by omega)]

private lemma skipPairEmb_succ_mod {m : ℕ} [NeZero m] (i : ℕ) (hi : i + 1 < m + 2) (x : Fin m) :
    skipPairEmb i ⟨(x.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ =
      if x.val = (if i = 0 then m - 1 else i - 1) then
        ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩
      else ⟨((skipPairEmb i x).val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
  have hm := NeZero.pos m
  by_cases hxp : x.val = (if i = 0 then m - 1 else i - 1)
  · simp only [hxp, ↓reduceIte]; apply Fin.ext; rw [skipPairEmb_val]
    by_cases hi0 : i = 0
    · simp [hi0, show (m - 1 + 1) % m = 0 by rw [show m - 1 + 1 = m by omega, Nat.mod_self],
        Nat.mod_eq_of_lt (show 2 < m + 2 by omega)]
    · by_cases him : i = m
      · simp [him, show (m - 1 + 1) % m = 0 by rw [show m - 1 + 1 = m by omega, Nat.mod_self],
          show (m + 2) % (m + 2) = 0 from Nat.mod_self _, hm]
      · simp [hi0, show (i - 1 + 1) % m = i by rw [show i - 1 + 1 = i by omega,
          Nat.mod_eq_of_lt (by omega)], Nat.mod_eq_of_lt (show i + 2 < m + 2 by omega)]
  · simp only [hxp, ↓reduceIte]; apply Fin.ext; rw [skipPairEmb_val, skipPairEmb_val]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte] at hxp
      simp [hi0, Nat.mod_eq_of_lt (show x.val + 1 < m by omega),
        Nat.mod_eq_of_lt (show x.val + 2 + 1 < m + 2 by omega)]
    · simp only [hi0, ↓reduceIte] at hxp
      by_cases hxi : x.val < i
      · simp [hxi, show x.val + 1 < i by omega, Nat.mod_eq_of_lt (show x.val + 1 < m by omega),
          Nat.mod_eq_of_lt (show x.val + 1 < m + 2 by omega)]
      · by_cases hxm : x.val + 1 = m
        · simp [hxi, show (x.val + 1) % m = 0 by rw [hxm, Nat.mod_self],
            show (x.val + 2 + 1) % (m + 2) = 0 by
              rw [show x.val + 2 + 1 = m + 2 by omega, Nat.mod_self], show 0 < i by omega]
        · simp [hxi, show ¬ (x.val + 1 < i) by omega,
            Nat.mod_eq_of_lt (show x.val + 1 < m by omega),
            Nat.mod_eq_of_lt (show x.val + 2 + 1 < m + 2 by omega)]

private lemma skipPairEmb_pred_succ {m : ℕ} (i : ℕ) (hi : i + 1 < m + 2) {x : Fin m}
    (hx : x.val = (if i = 0 then m - 1 else i - 1)) :
    (⟨((skipPairEmb i x).val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
      ⟨i, by omega⟩ := by
  apply Fin.ext; rw [skipPairEmb_val]; by_cases hi0 : i = 0
  · simp [hi0, show x.val + 2 + 1 = m + 2 by simp only [hi0, ↓reduceIte] at hx; omega]
  · have hx' : x.val = i - 1 := by simpa [hi0] using hx
    simp [show x.val < i by omega, show x.val + 1 = i by omega,
      Nat.mod_eq_of_lt (show i < m + 2 by omega)]

theorem contract_entryTuple_correspondence {k m : ℕ} [NeZero m]
    (σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))) (ε : Fin (m + 2) → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k))
    (hglue : ∀ r : Fin k,
      π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) = π.part (η r, ⟨i, by omega⟩)) :
    let T := stripHypergraph k (m + 2) σ ε
    let T' := stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)
    let π' := contractVertPart π i
    let φ : π'.parts → π.parts := fun B ↦
      ⟨π.part (contractVertMap k m i (π'.nonempty_of_mem_parts B.2).choose),
        π.part_mem.2 (mem_univ _)⟩
    Function.Injective φ ∧
      ∀ x : Fin m, φ ∘ entryTuple (T'.quotient π') x =
        entryTuple (T.quotient π) (skipPairEmb i x) := by
  set T := stripHypergraph k (m + 2) σ ε
  set T' := stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)
  set π' := contractVertPart π i
  let φ : π'.parts → π.parts := fun B ↦
    ⟨π.part (contractVertMap k m i (π'.nonempty_of_mem_parts B.2).choose),
      π.part_mem.2 (mem_univ _)⟩
  have hφ_part : ∀ p : Fin k × Fin m,
      φ ⟨π'.part p, π'.part_mem.2 (mem_univ _)⟩ =
        ⟨π.part (contractVertMap k m i p), π.part_mem.2 (mem_univ _)⟩ := fun p ↦
    Subtype.ext ((mem_part_contractVertPart_iff π i p _).1
      (π'.nonempty_of_mem_parts (π'.part_mem.2 (mem_univ p))).choose_spec).symm
  have hφ_inj : Function.Injective φ := fun B₁ B₂ hB ↦ by
    have hm : _ ∈ π'.part _ := (mem_part_contractVertPart_iff π i _ _).2 (congrArg Subtype.val hB)
    rw [π'.part_eq_of_mem B₁.2 (π'.nonempty_of_mem_parts B₁.2).choose_spec] at hm
    exact Subtype.ext (π'.eq_of_mem_parts B₁.2 B₂.2 hm (π'.nonempty_of_mem_parts B₂.2).choose_spec)
  refine ⟨hφ_inj, fun x ↦ ?_⟩; set e := skipPairEmb i x
  rw [entryTuple_eq_joinIdx (T'.quotient π') x, entryTuple_eq_joinIdx (T.quotient π) e,
    ← Function.comp_assoc, comp_joinIdx]
  have hout : φ ∘ (T'.quotient π').output x = (T.quotient π).output e := funext fun r ↦ by
    simp [T, T', e, hφ_part, contractVertMap_apply]
  by_cases hxp : x.val = (if i = 0 then m - 1 else i - 1)
  · have hin_twist : φ ∘ (T'.quotient π').input x = ((T.quotient π).input e) ∘ η :=
        funext fun r ↦ by
      dsimp only [Function.comp_apply, T, T']
      rw [quotient_input, quotient_input, stripHypergraph_input, stripHypergraph_input, hφ_part]
      apply Subtype.ext; dsimp only [contractVertMap]
      rw [skipPairEmb_succ_mod i hi x, ite_eq_left_of_eq_true _ _ (eq_true hxp),
        skipPairEmb_pred_succ i hi hxp]
      exact hglue r
    rw [hout, hin_twist, quotient_adj, quotient_perm, quotient_adj, quotient_perm,
      show T'.perm x = (if ε e then permGluing η⁻¹ 1 else permGluing 1 η⁻¹) * σ e by
        simp [T', contractPerm_def, hxp, e],
      show T'.adj x = ε e by simp [T', contractAdj_apply, e],
      stripHypergraph_adj, stripHypergraph_perm,
      show joinIdx ((T.quotient π).output e) ((T.quotient π).input e ∘ η) =
          joinIdx ((T.quotient π).output e) ((T.quotient π).input e) ∘ permGluing 1 η by
        rw [joinIdx_comp_permGluing]; simp, Function.comp_assoc]
    congr 1; ext r; cases hε : ε e
    · have hc : permGluing 1 η * (1 * (permGluing 1 η⁻¹ * σ e)) = 1 * σ e := by
        rw [one_mul, one_mul, ← mul_assoc, permGluing_mul, one_mul, mul_inv_cancel, permGluing_one,
          one_mul]
      simpa [mul_assoc] using congrArg (fun g : Equiv.Perm (Fin (2 * k)) ↦ (g r).val) hc
    · have hc : permGluing 1 η * (swapPerm k * (permGluing η⁻¹ 1 * σ e)) =
          swapPerm k * σ e := by
        rw [← mul_assoc (swapPerm k), swapPerm_conj_permGluing, ← mul_assoc, ← mul_assoc,
          permGluing_mul, one_mul, mul_inv_cancel, permGluing_one, one_mul]
      simpa [mul_assoc] using congrArg (fun g : Equiv.Perm (Fin (2 * k)) ↦ (g r).val) hc
  · have hin_eq : φ ∘ (T'.quotient π').input x = (T.quotient π).input e := funext fun r ↦ by
      dsimp only [Function.comp_apply, T, T']
      rw [quotient_input, quotient_input, stripHypergraph_input, stripHypergraph_input, hφ_part]
      apply Subtype.ext; dsimp only [contractVertMap]
      rw [skipPairEmb_succ_mod i hi x, ite_eq_right_of_eq_false _ _ (eq_false hxp)]
    rw [hout, hin_eq, quotient_adj, quotient_perm, quotient_adj, quotient_perm,
      stripHypergraph_adj, stripHypergraph_perm, contractAdj_apply, contractPerm_def,
      stripHypergraph_adj, stripHypergraph_perm]
    simp [hxp, e]

theorem contract_entryTuple_eq_iff {k m : ℕ} [NeZero m]
    (σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))) (ε : Fin (m + 2) → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k))
    (hglue : ∀ r : Fin k,
      π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) = π.part (η r, ⟨i, by omega⟩))
    (x₁ x₂ : Fin m) :
    entryTuple ((stripHypergraph k (m + 2) σ ε).quotient π) (skipPairEmb i x₁) =
        entryTuple ((stripHypergraph k (m + 2) σ ε).quotient π) (skipPairEmb i x₂) ↔
      entryTuple
          ((stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)).quotient
            (contractVertPart π i)) x₁ =
        entryTuple
          ((stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)).quotient
            (contractVertPart π i)) x₂ := by
  have ⟨hφ_inj, hφ_eq⟩ := contract_entryTuple_correspondence σ ε π i hi η hglue
  rw [← hφ_eq x₁, ← hφ_eq x₂]
  exact ⟨fun h ↦ funext fun r ↦ hφ_inj (congrFun h r), fun h ↦ by rw [h]⟩

theorem contract_isContributingPartition {k m : ℕ} [NeZero m]
    {σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))} {ε : Fin (m + 2) → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2)))}
    (hπ : IsContributingPartition (stripHypergraph k (m + 2) σ ε) π)
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k))
    (hpair : entryTuple ((stripHypergraph k (m + 2) σ ε).quotient π) ⟨i + 1, hi⟩ =
      entryTuple ((stripHypergraph k (m + 2) σ ε).quotient π) ⟨i, by omega⟩)
    (hglue : ∀ r : Fin k,
      π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) = π.part (η r, ⟨i, by omega⟩))
    (hcol_inj : Function.Injective (fun r : Fin k ↦ π.part (r, ⟨i + 1, hi⟩)))
    (hcol_disj : ∀ (r s : Fin k) (c : Fin (m + 2)), c.val ≠ i + 1 →
      π.part (r, ⟨i + 1, hi⟩) ≠ π.part (s, c)) :
    let T := stripHypergraph k (m + 2) σ ε
    let T' := stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)
    let π' := contractVertPart π i
    IsContributingPartition T' π' ∧
      inducedEdgePartition (T'.quotient π') =
        contractEdgePartition (inducedEdgePartition (T.quotient π)) i := by
  set T := stripHypergraph k (m + 2) σ ε
  set T' := stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)
  set π' := contractVertPart π i
  have hπ' := (isContributingPartition_iff T π).mp hπ
  have hpart_eq : inducedEdgePartition (T'.quotient π') =
      contractEdgePartition (inducedEdgePartition (T.quotient π)) i := by
    apply Finpartition.ext_of_part; intro x _; ext y
    rw [mem_part_inducedEdgePartition_iff, mem_part_contractEdgePartition_iff,
      mem_part_inducedEdgePartition_iff, contract_entryTuple_eq_iff σ ε π i hi η hglue]
  have hV_card : π'.parts.card + k = π.parts.card := by
    let S₁ := Finset.univ.image (fun p : Fin k × Fin m ↦ π.part (contractVertMap k m i p))
    let S₂ := Finset.univ.image (fun r : Fin k ↦ π.part (r, ⟨i + 1, hi⟩))
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun B h1 h2 ↦ by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨r, -, hr⟩ := Finset.mem_image.1 h2
      exact hcol_disj r p.1 (skipPairEmb i p.2) (skipPairEmb_ne_pair i p.2).2 hr
    have hunion : S₁ ∪ S₂ = π.parts := by
      ext B; simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h ▸ π.part_mem.2 (mem_univ _))
        (fun ⟨_, h⟩ ↦ h ▸ π.part_mem.2 (mem_univ _)), fun hB ↦ ?_⟩
      obtain ⟨⟨r, c⟩, hrc⟩ := π.nonempty_of_mem_parts hB; rw [← π.part_eq_of_mem hB hrc]
      by_cases hc1 : c.val = i + 1
      · exact Or.inr ⟨r, congrArg (fun c' ↦ π.part (r, c')) (Fin.ext hc1).symm⟩
      · by_cases hc0 : c.val = i
        · refine Or.inl ⟨(η⁻¹ r, wrapColIdx i hi), ?_⟩
          rw [contractVertMap_apply, skipPairEmb_wrapColIdx i hi, hglue (η⁻¹ r),
            Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          exact congrArg (fun c' ↦ π.part (r, c')) (show c = ⟨i, by omega⟩ from Fin.ext hc0).symm
        · obtain ⟨x, hx⟩ := exists_skipPairEmb_eq i hi (u := c) ⟨hc0, hc1⟩
          exact Or.inl ⟨(r, x), by simp [contractVertMap_apply, hx]⟩
    calc π'.parts.card + k = S₁.card + S₂.card := by
          dsimp only [π']
          rw [contractVertPart, card_parts_kerPart, Finset.card_image_of_injective _ hcol_inj,
            Finset.card_univ, Fintype.card_fin]
      _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = π.parts.card := by rw [hunion]
  have hB := (pair_part_of_isPairing ((isPairing_inducedEdgePartition_iff _).2 hπ'.2)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
    ((mem_part_inducedEdgePartition_iff _ _ _).2 hpair.symm)).2
  have hpair' : (inducedEdgePartition (T'.quotient π')).IsPairing := by
    rw [hpart_eq, Finpartition.isPairing_iff_part]; intro x _
    rw [← Finset.card_image_of_injective _ (skipPairEmb i).injective,
      image_part_contractEdgePartition _ i hi hB x,
      Finpartition.isPairing_iff_part.1 ((isPairing_inducedEdgePartition_iff _).2 hπ'.2) _
        (mem_univ _)]
  have hdep_card : (depClasses (T'.quotient π')).card + 1 = (depClasses (T.quotient π)).card := by
    have h1 := ((isPairing_inducedEdgePartition_iff _).2 hπ'.2).card_eq_two_mul
    have h2 := hpair'.card_eq_two_mul
    simp only [card_parts_inducedEdgePartition, Finset.card_univ, Fintype.card_fin] at h1 h2; omega
  dsimp only; rw [isContributingPartition_iff]
  refine ⟨⟨?_, (isPairing_inducedEdgePartition_iff _).1 hpair'⟩, hpart_eq⟩
  have h0 := hπ'.1
  have hV' : (π'.parts.card : ℤ) + k = π.parts.card := by exact_mod_cast hV_card
  have hE' : ((depClasses (T'.quotient π')).card : ℤ) + 1 = (depClasses (T.quotient π)).card := by
    exact_mod_cast hdep_card
  nlinarith

theorem firstBacktrack_col_props {k m : ℕ} (hk : 1 ≤ k)
    {σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))} {ε : Fin (m + 2) → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2)))}
    (hπ : IsContributingPartition (stripHypergraph k (m + 2) σ ε) π)
    (i : ℕ) (hi : i + 1 < m + 2)
    (hb_eq : firstBacktrack hk σ ε π hπ = ⟨i + 1, hi⟩) :
    let T := stripHypergraph k (m + 2) σ ε
    let η := firstBacktrackTwist hk σ ε π hπ
    entryTuple (T.quotient π) ⟨i + 1, hi⟩ = entryTuple (T.quotient π) ⟨i, by omega⟩ ∧
      (∀ r : Fin k, π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) =
        π.part (η r, ⟨i, by omega⟩)) ∧
      Function.Injective (fun r : Fin k ↦ π.part (r, ⟨i + 1, hi⟩)) ∧
      (∀ (r s : Fin k) (c : Fin (m + 2)), c.val ≠ i + 1 →
        π.part (r, ⟨i + 1, hi⟩) ≠ π.part (s, c)) := by
  have ⟨hpair_b, _, _, hdisj_e⟩ := firstBacktrack_pairs_pred hk hπ
  refine ⟨by simpa [hb_eq] using hpair_b,
    fun r ↦ by simpa [hb_eq] using firstBacktrackTwist_spec hk hπ r,
    fun r₁ r₂ hr ↦ (prefix_cols_injective_before_firstBacktrack hk hπ
      (by simp [hb_eq]) (by simp [hb_eq]) hr).1, fun r s c hc heq ↦ ?_⟩
  by_cases hci : c.val = i
  · have := congrArg Fin.val (prefix_cols_injective_before_firstBacktrack hk hπ
      (by simp [hb_eq]) (by simp [hb_eq, hci]) heq).2
    simp [hci] at this
  · refine hdisj_e c (fun h ↦ hci (by simpa [hb_eq] using congrArg Fin.val h))
      (fun h ↦ hc (by simpa [hb_eq] using congrArg Fin.val h)) r ?_
    rw [mem_edgeSupport_strip_iff]; exact Or.inl ⟨s, by rw [hb_eq]; exact heq.symm⟩

/-- Noncrossingness of the induced edge partition (`\label{LoomLemma}`, part 1): for $k \ge 1$
and any contributing partition $\pi$ of `stripHypergraph k L σ ε`, the induced dependence-class
partition is a noncrossing pair partition of `Fin L`. -/
theorem isNoncrossing_inducedEdgePartition {k L : ℕ} [NeZero L] (hk : 1 ≤ k)
    {σ : Fin L → Equiv.Perm (Fin (2 * k))} {ε : Fin L → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin L))}
    (hπ : IsContributingPartition (stripHypergraph k L σ ε) π) :
    (inducedEdgePartition ((stripHypergraph k L σ ε).quotient π)).IsNoncrossing ∧
      (inducedEdgePartition ((stripHypergraph k L σ ε).quotient π)).IsPairing := by
  have hπ0 := (isContributingPartition_iff _ π).mp hπ
  refine ⟨?_, (isPairing_inducedEdgePartition_iff _).2 hπ0.2⟩
  have hmain : ∀ (L : ℕ) [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
      (π : Finpartition (Finset.univ : Finset (Fin k × Fin L))),
      IsContributingPartition (stripHypergraph k L σ ε) π →
        (inducedEdgePartition ((stripHypergraph k L σ ε).quotient π)).IsNoncrossing := by
    intro L₀; induction L₀ using Nat.strong_induction_on with
    | _ L' ih =>
      intro _ σ' ε' π' hπ_in
      have hπ_in' := (isContributingPartition_iff _ π').mp hπ_in
      have ⟨_, h2L, _, _⟩ := even_length_of_isContributingPartition hπ_in
      by_cases hL2 : L' = 2
      · subst hL2
        have htop : inducedEdgePartition ((stripHypergraph k 2 σ' ε').quotient π') = ⊤ := by
          have hc := ((isPairing_inducedEdgePartition_iff _).2 hπ_in'.2).card_eq_two_mul
          simp only [Finset.card_univ, Fintype.card_fin] at hc
          exact (Finpartition.card_parts_eq_one_iff Finset.univ_nonempty.ne_empty).1 (by omega)
        rw [htop]; exact Finpartition.isNoncrossing_top
      · obtain ⟨m, rfl⟩ : ∃ m, L' = m + 2 := ⟨L' - 2, by omega⟩
        have : NeZero m := ⟨by omega⟩
        set T := stripHypergraph k (m + 2) σ' ε'; set b := firstBacktrack hk σ' ε' π' hπ_in
        have hb := (firstBacktrack_spec hk hπ_in).1
        set i : ℕ := b.val - 1; have hi : i + 1 < m + 2 := by have := b.isLt; omega
        have hb_eq : b = ⟨i + 1, hi⟩ := Fin.ext (by simp [i]; omega)
        have ⟨hpair', hglue, hcol_inj, hcol_disj⟩ := firstBacktrack_col_props hk hπ_in i hi hb_eq
        have ⟨hπ_c, hpart_c⟩ := contract_isContributingPartition hπ_in i hi
          (firstBacktrackTwist hk σ' ε' π' hπ_in) hpair' hglue hcol_inj hcol_disj
        have hnc' :
            (contractEdgePartition (inducedEdgePartition (T.quotient π')) i).IsNoncrossing :=
          hpart_c ▸ ih m (by omega) _ _ _ hπ_c
        set ξ := inducedEdgePartition (T.quotient π')
        have hB := (pair_part_of_isPairing ((isPairing_inducedEdgePartition_iff _).2 hπ_in'.2)
          (fun h ↦ by have := congrArg Fin.val h; simp at this)
          ((mem_part_inducedEdgePartition_iff _ _ _).2 hpair'.symm)).1
        have hB1 : ξ.part ⟨i + 1, hi⟩ = {⟨i, by omega⟩, ⟨i + 1, hi⟩} := by
          rw [← hB]; exact (ξ.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).1
            (by rw [hB]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hnotB : ∀ u v : Fin (m + 2), u ∈ ξ.part v → (v.val = i ∨ v.val = i + 1) →
            u.val = i ∨ u.val = i + 1 := fun u v huv hv ↦ by
          rcases hv with hv | hv
          · rw [show v = ⟨i, by omega⟩ from Fin.ext hv, hB, Finset.mem_insert,
              Finset.mem_singleton] at huv; exact huv.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
          · rw [show v = ⟨i + 1, hi⟩ from Fin.ext hv, hB1, Finset.mem_insert,
              Finset.mem_singleton] at huv; exact huv.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
        rw [Finpartition.isNoncrossing_iff_part]; intro a _ b' _ c hc d hd hab hbc hcd
        have hout : ∀ {u v : Fin (m + 2)}, u ∈ ξ.part v → v.val + 1 < u.val →
            (v.val ≠ i ∧ v.val ≠ i + 1) ∧ (u.val ≠ i ∧ u.val ≠ i + 1) := fun huv hgap ↦
          ⟨⟨fun h ↦ by have := hnotB _ _ huv (.inl h); omega,
            fun h ↦ by have := hnotB _ _ huv (.inr h); omega⟩,
           ⟨fun h ↦ by have := hnotB _ _ (ξ.mem_part_comm.1 huv) (.inl h); omega,
            fun h ↦ by have := hnotB _ _ (ξ.mem_part_comm.1 huv) (.inr h); omega⟩⟩
        have ⟨ha_out, hc_out⟩ := hout hc (by rw [Fin.lt_def] at hab hbc; omega)
        have ⟨hb_out, hd_out⟩ := hout hd (by rw [Fin.lt_def] at hbc hcd; omega)
        obtain ⟨xa, rfl⟩ := exists_skipPairEmb_eq i hi ha_out
        obtain ⟨xb, rfl⟩ := exists_skipPairEmb_eq i hi hb_out
        obtain ⟨xc, rfl⟩ := exists_skipPairEmb_eq i hi hc_out
        obtain ⟨xd, rfl⟩ := exists_skipPairEmb_eq i hi hd_out
        have hnc_p := Finpartition.isNoncrossing_iff_part.1 hnc' xa (mem_univ _) xb (mem_univ _)
          xc ((mem_part_contractEdgePartition_iff ξ i xa xc).2 hc)
          xd ((mem_part_contractEdgePartition_iff ξ i xb xd).2 hd)
          ((skipPairEmb i).lt_iff_lt.1 hab) ((skipPairEmb i).lt_iff_lt.1 hbc)
          ((skipPairEmb i).lt_iff_lt.1 hcd)
        exact ((ξ.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).1
          ((mem_part_contractEdgePartition_iff ξ i xa xb).1
            (hnc_p ▸ (contractEdgePartition ξ i).mem_part_self.2 (mem_univ xb)))).symm
  exact hmain L σ ε π hπ

end PairContraction

end Papers.arxiv_2307_11439
