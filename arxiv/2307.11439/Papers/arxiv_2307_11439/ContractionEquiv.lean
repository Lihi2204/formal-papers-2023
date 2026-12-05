module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.PairContraction

import Mathlib.Tactic.Linarith
import TauCeti.Order.Partition.Finpartition

/-!
# Vertex Expansion and the Fixed-Pairing Contraction Bijection

Vertex-partition expansion inverse to pair contraction, injectivity of every column in a
contributing vertex partition, and the exact contraction equivalence
`contributingPartition_pairingEquiv` classifying contributing partitions of `stripHypergraph`
that induce a fixed noncrossing pairing $\xi$.

## Main declarations

- `expandVertPart`: inverse vertex-partition expansion inserting column `i + 1` and twisting
  column `i` by `η`.
- `contractVertPart_expandVertPart`, `expandVertPart_contractVertPart`: mutual inverse laws.
- `all_cols_injective_of_isContributingPartition`: every column of a contributing partition has
  pairwise distinct quotient vertices.
- `expand_isContributingPartition`: expansion preserves the contributing-partition property and
  realizes $\xi$.
- `contributingPartition_pairingEquiv`: bijection between contributing partitions realizing $\xi$
  and pairs `(η, π')` (`\label{LoomLemma}`, combinatorial core).

## Source correspondence

Formalizes the contraction bijection in the proof of Lemma `\label{LoomLemma}` (Section 5.4,
Figure `\ref{fig_4_Conclu}`) of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2307_11439

section ContractionEquivalence

private def expandVertKey {k m : ℕ} [NeZero m]
    (π' : Finpartition (Finset.univ : Finset (Fin k × Fin m)))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k))
    (p : Fin k × Fin (m + 2)) : Finset (Fin k × Fin m) ⊕ Fin k :=
  if h1 : p.2.val = i + 1 then Sum.inr p.1
  else if h0 : p.2.val = i then Sum.inl (π'.part (η⁻¹ p.1, wrapColIdx i hi))
  else if hlt : p.2.val < i then Sum.inl (π'.part (p.1, ⟨p.2.val, by omega⟩))
  else Sum.inl (π'.part (p.1, ⟨p.2.val - 2, by have := p.2.isLt; omega⟩))

/-- Inverse vertex-partition expansion inserting fresh column `i + 1` and gluing `(r, i+2)` to
`(η r, i)`. -/
def expandVertPart {k m : ℕ} [NeZero m]
    (π' : Finpartition (Finset.univ : Finset (Fin k × Fin m)))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k)) :
    Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))) :=
  kerPart (expandVertKey π' i hi η)

private lemma expandVertKey_contractVertMap {k m : ℕ} [NeZero m]
    (π' : Finpartition (Finset.univ : Finset (Fin k × Fin m)))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k)) (p : Fin k × Fin m) :
    expandVertKey π' i hi η (contractVertMap k m i p) = Sum.inl (π'.part p) := by
  simp only [expandVertKey, contractVertMap_apply, skipPairEmb_val]
  by_cases hlt : p.2.val < i
  · simp [hlt, show p.2.val ≠ i + 1 by omega, show p.2.val ≠ i by omega]
  · simp [hlt, show p.2.val + 2 ≠ i + 1 by omega, show p.2.val + 2 ≠ i by omega,
      show ¬ (p.2.val + 2 < i) by omega]

theorem contractVertPart_expandVertPart {k m : ℕ} [NeZero m]
    (π' : Finpartition (Finset.univ : Finset (Fin k × Fin m)))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k)) :
    contractVertPart (expandVertPart π' i hi η) i = π' := by
  apply Finpartition.ext_of_part; intro p _; ext q
  rw [mem_part_contractVertPart_iff,
    ← (expandVertPart π' i hi η).mem_part_iff_part_eq_part (mem_univ _) (mem_univ _),
    expandVertPart, mem_part_kerPart_iff, expandVertKey_contractVertMap,
    expandVertKey_contractVertMap, Sum.inl.injEq,
    ← π'.mem_part_iff_part_eq_part (mem_univ q) (mem_univ p)]

theorem expandVertPart_contractVertPart {k m : ℕ} [NeZero m]
    (π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))))
    (i : ℕ) (hi : i + 1 < m + 2) (η : Equiv.Perm (Fin k))
    (hglue : ∀ r : Fin k,
      π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) = π.part (η r, ⟨i, by omega⟩))
    (hcol_inj : Function.Injective (fun r : Fin k ↦ π.part (r, ⟨i + 1, hi⟩)))
    (hcol_disj : ∀ (r s : Fin k) (c : Fin (m + 2)), c.val ≠ i + 1 →
      π.part (r, ⟨i + 1, hi⟩) ≠ π.part (s, c)) :
    expandVertPart (contractVertPart π i) i hi η = π := by
  have hrep : ∀ p : Fin k × Fin (m + 2), p.2.val ≠ i + 1 → ∃ q₀ : Fin k × Fin m,
      expandVertKey (contractVertPart π i) i hi η p = Sum.inl ((contractVertPart π i).part q₀) ∧
        π.part (contractVertMap k m i q₀) = π.part p := by
    intro ⟨r, c⟩ hc1
    by_cases hci : c.val = i
    · refine ⟨(η⁻¹ r, wrapColIdx i hi), by simp [expandVertKey, hci], ?_⟩
      rw [contractVertMap_apply, skipPairEmb_wrapColIdx i hi, hglue (η⁻¹ r),
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact congrArg (fun c' ↦ π.part (r, c')) (show c = ⟨i, by omega⟩ from Fin.ext hci).symm
    · obtain ⟨x, hx⟩ := exists_skipPairEmb_eq i hi (u := c) ⟨hci, hc1⟩
      exact ⟨(r, x), by
        simpa [contractVertMap_apply, hx] using
          expandVertKey_contractVertMap (contractVertPart π i) i hi η (r, x),
        by simp [contractVertMap_apply, hx]⟩
  apply Finpartition.ext_of_part; intro p _; ext q
  rw [expandVertPart, mem_part_kerPart_iff,
    π.mem_part_iff_part_eq_part (mem_univ q) (mem_univ p), eq_comm]
  by_cases hp1 : p.2.val = i + 1 <;> by_cases hq1 : q.2.val = i + 1
  · rw [show p = (p.1, ⟨i + 1, hi⟩) from Prod.ext rfl (Fin.ext hp1),
      show q = (q.1, ⟨i + 1, hi⟩) from Prod.ext rfl (Fin.ext hq1)]
    simp only [expandVertKey, ↓reduceDIte, Sum.inr.injEq]
    exact ⟨fun h ↦ by rw [h], fun h ↦ hcol_inj h⟩
  · obtain ⟨q₀, hq₀_k, _⟩ := hrep q hq1
    rw [hq₀_k, show p = (p.1, ⟨i + 1, hi⟩) from Prod.ext rfl (Fin.ext hp1)]
    simp only [expandVertKey, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun h ↦ hcol_disj p.1 q.1 q.2 hq1 h.symm
  · obtain ⟨p₀, hp₀_k, _⟩ := hrep p hp1
    rw [hp₀_k, show q = (q.1, ⟨i + 1, hi⟩) from Prod.ext rfl (Fin.ext hq1)]
    simp only [expandVertKey, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun h ↦ hcol_disj q.1 p.1 p.2 hp1 h
  · obtain ⟨p₀, hp₀_k, hp₀_p⟩ := hrep p hp1; obtain ⟨q₀, hq₀_k, hq₀_p⟩ := hrep q hq1
    rw [hp₀_k, hq₀_k, Sum.inl.injEq,
      ← (contractVertPart π i).mem_part_iff_part_eq_part (mem_univ q₀) (mem_univ p₀),
      mem_part_contractVertPart_iff, hp₀_p, hq₀_p, eq_comm]

theorem firstBacktrack_eq_of_first_adjacent_block {k m : ℕ} (hk : 1 ≤ k)
    {σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))} {ε : Fin (m + 2) → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2)))}
    (hπ : IsContributingPartition (stripHypergraph k (m + 2) σ ε) π)
    (i : ℕ) (hi : i + 1 < m + 2)
    (hξ_B : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) ∈
      (inducedEdgePartition ((stripHypergraph k (m + 2) σ ε).quotient π)).parts)
    (hξ_min : ∀ j : ℕ, (hj : j + 1 < m + 2) →
      ({⟨j, by omega⟩, ⟨j + 1, hj⟩} : Finset (Fin (m + 2))) ∈
        (inducedEdgePartition ((stripHypergraph k (m + 2) σ ε).quotient π)).parts → i ≤ j) :
    firstBacktrack hk σ ε π hπ = ⟨i + 1, hi⟩ := by
  set T := stripHypergraph k (m + 2) σ ε; set b := firstBacktrack hk σ ε π hπ
  have hπ' := (isContributingPartition_iff T π).mp hπ
  have ⟨hb, _, hmin⟩ := firstBacktrack_spec hk hπ
  have ⟨hpair_b, _, _, _⟩ := firstBacktrack_pairs_pred hk hπ
  have hbm1_mem := (pair_part_of_isPairing ((isPairing_inducedEdgePartition_iff _).2 hπ'.2)
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    ((mem_part_inducedEdgePartition_iff _ _ _).2 hpair_b.symm)).2
  have hi_le : i ≤ b.val - 1 := hξ_min (b.val - 1) (by have := b.isLt; omega)
    (by rwa [show (⟨b.val - 1 + 1, by have := b.isLt; omega⟩ : Fin (m + 2)) = b from
      Fin.ext (by simp; omega)])
  have hle_i : b.val ≤ i + 1 := by
    by_contra hgt; apply hmin ⟨i + 1, hi⟩ (by simp; omega)
    have hentry : entryTuple (T.quotient π) ⟨i, by omega⟩ =
        entryTuple (T.quotient π) ⟨i + 1, hi⟩ := by
      rw [← mem_part_inducedEdgePartition_iff,
        (inducedEdgePartition (T.quotient π)).part_eq_of_mem hξ_B (Finset.mem_insert_self _ _)]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [prefixSkeletonEdges_def]
    exact Finset.mem_image.2 ⟨⟨i, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, by simp⟩,
      by rw [edgeSupport_def, edgeSupport_def, hentry]⟩
  exact Fin.ext (by simp; omega)

/-- Every column of a contributing partition consists of $k$ pairwise distinct quotient vertices.
-/
theorem all_cols_injective_of_isContributingPartition {k m : ℕ} [NeZero m] (hk : 1 ≤ k)
    {σ : Fin m → Equiv.Perm (Fin (2 * k))} {ε : Fin m → Bool}
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin m))}
    (hπ : IsContributingPartition (stripHypergraph k m σ ε) π) (c : Fin m) :
    Function.Injective (fun r : Fin k ↦ π.part (r, c)) := by
  set T := stripHypergraph k m σ ε; have ⟨hq, _⟩ := loomQ_eq_zero_of_isContributingPartition hk hπ
  rcases c with ⟨cv, hcv⟩
  induction cv using Nat.strong_induction_on with
  | _ cv ih =>
    by_cases h0 : cv = 0
    · subst h0; exact (loomQ_zero_eq_zero_iff T π).1 (hq 0 (Nat.zero_le m))
    · set ℓ := cv - 1; have hℓm : ℓ < m := by omega
      by_cases hbt : edgeSupport (T.quotient π) ⟨ℓ, hℓm⟩ ∈ prefixSkeletonEdges T π ℓ
      · let Se := Finset.univ.filter fun e : Fin m ↦ e.val < ℓ ∧
          edgeSupport (T.quotient π) e = edgeSupport (T.quotient π) ⟨ℓ, hℓm⟩
        have he_ne : Se.Nonempty := by
          rw [prefixSkeletonEdges_def] at hbt
          obtain ⟨e₀, he₀_f, he₀_eq⟩ := Finset.mem_image.1 hbt
          exact ⟨e₀, Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 he₀_f).2, he₀_eq⟩⟩
        set e₀ := Se.min' he_ne; have he₀_mem := Finset.mem_filter.1 (Se.min'_mem he_ne)
        have he₀_not : edgeSupport (T.quotient π) e₀ ∉ prefixSkeletonEdges T π e₀.val := by
          intro hmem0; rw [prefixSkeletonEdges_def] at hmem0
          obtain ⟨e₁, he₁_f, he₁_eq⟩ := Finset.mem_image.1 hmem0
          have he₁_lt := (Finset.mem_filter.1 he₁_f).2
          exact not_lt_of_ge (Finset.min'_le Se e₁ (Finset.mem_filter.2
            ⟨mem_univ _, he₁_lt.trans he₀_mem.2.1, he₁_eq.trans he₀_mem.2.2⟩)) he₁_lt
        obtain ⟨he₀_lt, hinj_in, hdisj_in⟩ := growth_step_props hk e₀.isLt
          (by rw [hq (e₀.val + 1) (by omega), hq e₀.val (by omega)]) he₀_not
        have hinj_out := ih e₀.val (by omega) e₀.isLt
        have hcard2k : (edgeSupport (T.quotient π) e₀).card = 2 * k := by
          rw [edgeSupport_eq_image_output_union_input, Finset.card_union_of_disjoint]
          · rw [Finset.card_image_of_injective _
                (fun _ _ h ↦ hinj_out (by simpa [T] using congrArg Subtype.val h)),
              show (T.quotient π).input e₀ = fun r ↦
                  ⟨π.part (r, ⟨e₀.val + 1, he₀_lt⟩), π.part_mem.2 (mem_univ _)⟩ from
                funext fun r ↦ by simp [T, Nat.mod_eq_of_lt he₀_lt],
              Finset.card_image_of_injective _ (fun _ _ h ↦ hinj_in (congrArg Subtype.val h)),
              Finset.card_univ, Fintype.card_fin]; omega
          · refine Finset.disjoint_left.2 fun B hB₁ hB₂ ↦ ?_
            obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.1 hB₁
            obtain ⟨r₂, -, hr₂⟩ := Finset.mem_image.1 hB₂
            simp only [T, quotient_input, stripHypergraph_input, Nat.mod_eq_of_lt he₀_lt] at hr₂
            apply hdisj_in r₂; rw [hr₂]
            rw [prefixQuotVerts_def, quotient_output, stripHypergraph_output]
            exact Finset.mem_image.2 ⟨(r₁, e₀), (mem_prefixVerts_iff _).2 le_rfl, rfl⟩
        rw [he₀_mem.2.2, edgeSupport_eq_image_output_union_input] at hcard2k
        have hle_u := Finset.card_union_le
          (Finset.univ.image ((T.quotient π).output ⟨ℓ, hℓm⟩))
          (Finset.univ.image ((T.quotient π).input ⟨ℓ, hℓm⟩))
        have hle1 : (Finset.univ.image ((T.quotient π).output ⟨ℓ, hℓm⟩)).card ≤ k :=
          Finset.card_image_le.trans (by simp)
        have hle2 : (Finset.univ.image ((T.quotient π).input ⟨ℓ, hℓm⟩)).card ≤ k :=
          Finset.card_image_le.trans (by simp)
        have hcard_in : (Finset.univ.image ((T.quotient π).input ⟨ℓ, hℓm⟩)).card = k := by omega
        have hcv_eq : (⟨(ℓ + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ⟨cv, hcv⟩ :=
          Fin.ext (by simp [ℓ, Nat.mod_eq_of_lt (show cv - 1 + 1 < m by omega)]; omega)
        exact fun r₁ r₂ hr ↦ (Finset.card_image_iff.1 (hcard_in.trans (Fintype.card_fin k).symm))
          (mem_univ r₁) (mem_univ r₂) (Subtype.ext (by simpa [T, hcv_eq] using hr))
      · obtain ⟨hlt, hinj, _⟩ := growth_step_props hk hℓm
          (by rw [hq (ℓ + 1) (by omega), hq ℓ (by omega)]) hbt
        simpa [show (⟨ℓ + 1, hlt⟩ : Fin m) = ⟨cv, hcv⟩ from Fin.ext (by simp [ℓ]; omega)] using hinj

theorem expand_isContributingPartition {k m : ℕ} [NeZero m] (hk : 1 ≤ k)
    {σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))} {ε : Fin (m + 2) → Bool}
    (ξ : Finpartition (Finset.univ : Finset (Fin (m + 2))))
    (i : ℕ) (hi : i + 1 < m + 2)
    (hB : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) ∈ ξ.parts)
    {η : Equiv.Perm (Fin k)}
    (hmatch : pairTwistMatch k (σ ⟨i, by omega⟩) (ε ⟨i, by omega⟩)
      (σ ⟨i + 1, hi⟩) (ε ⟨i + 1, hi⟩) η)
    {π' : Finpartition (Finset.univ : Finset (Fin k × Fin m))}
    (hπ' : IsContributingPartition
      (stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)) π')
    (hξ' : inducedEdgePartition
        ((stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)).quotient π') =
      contractEdgePartition ξ i) :
    let T := stripHypergraph k (m + 2) σ ε
    let π := expandVertPart π' i hi η
    IsContributingPartition T π ∧ inducedEdgePartition (T.quotient π) = ξ ∧
      (∀ r : Fin k, π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) =
        π.part (η r, ⟨i, by omega⟩)) := by
  set T := stripHypergraph k (m + 2) σ ε
  set T' := stripHypergraph k m (contractPerm σ ε i η) (contractAdj ε i)
  set π := expandVertPart π' i hi η
  have hπ'_0 := (isContributingPartition_iff T' π').mp hπ'
  have hpart_iff : ∀ p q, π.part p = π.part q ↔
      expandVertKey π' i hi η p = expandVertKey π' i hi η q := fun p q ↦ by
    rw [eq_comm, ← π.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
    exact mem_part_kerPart_iff _ p q
  have hglue : ∀ r : Fin k,
      π.part (r, ⟨(i + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩) = π.part (η r, ⟨i, by omega⟩) := by
    intro r; rw [hpart_iff]
    have hkey1 := expandVertKey_contractVertMap π' i hi η (r, wrapColIdx i hi)
    simp only [contractVertMap_apply, skipPairEmb_wrapColIdx i hi] at hkey1
    rw [hkey1]; simp [expandVertKey]
  have hπ'_eq : contractVertPart π i = π' := contractVertPart_expandVertPart π' i hi η
  have hcol_inj : Function.Injective (fun r : Fin k ↦ π.part (r, ⟨i + 1, hi⟩)) := fun r₁ r₂ hr ↦ by
    simpa [expandVertKey] using (hpart_iff _ _).1 hr
  have hcol_disj : ∀ (r s : Fin k) (c : Fin (m + 2)), c.val ≠ i + 1 →
      π.part (r, ⟨i + 1, hi⟩) ≠ π.part (s, c) := fun r s c hc hr ↦ by
    have h := (hpart_iff _ _).1 hr; simp only [expandVertKey, ↓reduceDIte, hc] at h; split_ifs at h
  have hinj_i : Function.Injective (entryTuple (T.quotient π) ⟨i, by omega⟩) := by
    rw [entryTuple_eq_joinIdx (T.quotient π) ⟨i, by omega⟩]
    have hnext : (⟨(i + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨i + 1, hi⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hi])
    refine Function.Injective.comp ((joinIdx_injective_iff _ _).2 ⟨fun r₁ r₂ hr ↦ ?_,
      fun r₁ r₂ hr ↦ hcol_inj (by simpa [T, hnext] using congrArg Subtype.val hr),
      fun r₁ r₂ hr ↦ (hcol_disj r₂ r₁ ⟨i, by omega⟩ (by simp))
        (by simpa [T, hnext] using (congrArg Subtype.val hr).symm)⟩) (Equiv.injective _)
    have h := (hpart_iff (r₁, ⟨i, by omega⟩) (r₂, ⟨i, by omega⟩)).1
      (by simpa [T] using congrArg Subtype.val hr)
    simp only [expandVertKey, show ¬ (i = i + 1) by omega, ↓reduceDIte, Sum.inl.injEq] at h
    exact η⁻¹.injective (all_cols_injective_of_isContributingPartition hk hπ' (wrapColIdx i hi) h)
  have hpair_i : entryTuple (T.quotient π) ⟨i, by omega⟩ =
      entryTuple (T.quotient π) ⟨i + 1, hi⟩ := by
    simpa using (entryTuple_pred_eq_iff_pairTwistMatch σ ε π (b := ⟨i + 1, hi⟩) (by simp) η
      (by simpa using hinj_i) (by simpa using hglue)).2 hmatch
  have hne_outside : ∀ x : Fin m,
      entryTuple (T.quotient π) (skipPairEmb i x) ≠ entryTuple (T.quotient π) ⟨i, by omega⟩ := by
    intro x heq
    have hmem : (⟨π.part (⟨0, hk⟩, ⟨i + 1, hi⟩), π.part_mem.2 (mem_univ _)⟩ : π.parts) ∈
        edgeSupport (T.quotient π) (skipPairEmb i x) := by
      rw [edgeSupport_def, heq, ← edgeSupport_def]
      exact strip_input_mem_edgeSupport σ ε π (e := ⟨i, by omega⟩) hi ⟨0, hk⟩
    rcases (mem_edgeSupport_strip_iff σ ε π (skipPairEmb i x) _).1 hmem with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hcol_disj ⟨0, hk⟩ s _ (skipPairEmb_ne_pair i x).2 hs.symm
    · have hne : ((skipPairEmb i x).val + 1) % (m + 2) ≠ i + 1 := by
        rw [skipPairEmb_val]; split_ifs with hx
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hlast : x.val + 2 + 1 = m + 2
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact hcol_disj ⟨0, hk⟩ s _ hne hs.symm
  have hξ_eq : inducedEdgePartition (T.quotient π) = ξ := by
    have hB0 : ξ.part ⟨i, by omega⟩ = {⟨i, by omega⟩, ⟨i + 1, hi⟩} :=
      ξ.part_eq_of_mem hB (Finset.mem_insert_self _ _)
    have hB1 : ξ.part ⟨i + 1, hi⟩ = {⟨i, by omega⟩, ⟨i + 1, hi⟩} :=
      ξ.part_eq_of_mem hB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hpair_ent : ∀ e : Fin (m + 2), e.val = i ∨ e.val = i + 1 →
        entryTuple (T.quotient π) e = entryTuple (T.quotient π) ⟨i, by omega⟩ ∧
        ξ.part e = {⟨i, by omega⟩, ⟨i + 1, hi⟩} := fun e h ↦ h.elim
      (fun h ↦ by rw [show e = ⟨i, by omega⟩ from Fin.ext h]; exact ⟨rfl, hB0⟩)
      (fun h ↦ by rw [show e = ⟨i + 1, hi⟩ from Fin.ext h]; exact ⟨hpair_i.symm, hB1⟩)
    have hnotB : ∀ x : Fin m,
        skipPairEmb i x ∉ ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) := fun x h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h
      have := skipPairEmb_ne_pair i x; omega
    apply Finpartition.ext_of_part; intro e₁ _; ext e₂; rw [mem_part_inducedEdgePartition_iff]
    by_cases h1 : e₁.val = i ∨ e₁.val = i + 1
    · rw [(hpair_ent e₁ h1).1, (hpair_ent e₁ h1).2]
      by_cases h2 : e₂.val = i ∨ e₂.val = i + 1
      · rw [(hpair_ent e₂ h2).1]
        exact ⟨fun _ ↦ h2.elim (fun h ↦ by rw [show e₂ = ⟨i, by omega⟩ from Fin.ext h]; simp)
          (fun h ↦ by rw [show e₂ = ⟨i + 1, hi⟩ from Fin.ext h]; simp), fun _ ↦ rfl⟩
      · obtain ⟨x₂, rfl⟩ := exists_skipPairEmb_eq i hi (u := e₂) (by omega)
        exact ⟨fun heq ↦ absurd heq.symm (hne_outside x₂), fun h ↦ absurd h (hnotB x₂)⟩
    · obtain ⟨x₁, rfl⟩ := exists_skipPairEmb_eq i hi (u := e₁) (by omega)
      by_cases h2 : e₂.val = i ∨ e₂.val = i + 1
      · rw [(hpair_ent e₂ h2).1]
        exact ⟨fun heq ↦ absurd heq (hne_outside x₁), fun h ↦
          absurd ((hpair_ent e₂ h2).2 ▸ ξ.mem_part_comm.1 h) (hnotB x₁)⟩
      · obtain ⟨x₂, rfl⟩ := exists_skipPairEmb_eq i hi (u := e₂) (by omega)
        rw [← mem_part_contractEdgePartition_iff ξ i x₁ x₂, ← hξ',
          mem_part_inducedEdgePartition_iff,
          contract_entryTuple_eq_iff σ ε π i hi η hglue x₁ x₂, hπ'_eq]
  have hV_card : π.parts.card = π'.parts.card + k := by
    let inlFn : Finset (Fin k × Fin m) → Finset (Fin k × Fin m) ⊕ Fin k := Sum.inl
    let inrFn : Fin k → Finset (Fin k × Fin m) ⊕ Fin k := Sum.inr
    have himg : Finset.univ.image (expandVertKey π' i hi η) =
        π'.parts.image inlFn ∪ Finset.univ.image inrFn := by
      ext y; simp only [Finset.mem_image, mem_univ, true_and, Finset.mem_union]
      refine ⟨fun ⟨⟨r, c⟩, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · subst hy; simp only [expandVertKey]
        split_ifs
        exacts [Or.inr ⟨r, rfl⟩, Or.inl ⟨_, π'.part_mem.2 (mem_univ _), rfl⟩,
          Or.inl ⟨_, π'.part_mem.2 (mem_univ _), rfl⟩, Or.inl ⟨_, π'.part_mem.2 (mem_univ _), rfl⟩]
      · rcases hy with ⟨B, hB, rfl⟩ | ⟨r, rfl⟩
        · obtain ⟨p, hp⟩ := π'.nonempty_of_mem_parts hB
          exact ⟨contractVertMap k m i p,
            by rw [expandVertKey_contractVertMap, π'.part_eq_of_mem hB hp]⟩
        · exact ⟨(r, ⟨i + 1, hi⟩), by simp [expandVertKey, inrFn]⟩
    have hdisj : Disjoint (π'.parts.image inlFn) (Finset.univ.image inrFn) :=
      Finset.disjoint_left.2 fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
        dsimp only [inlFn, inrFn] at h; cases h
    dsimp only [π]
    rw [expandVertPart, card_parts_kerPart, himg, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hpair_ξ : (inducedEdgePartition (T.quotient π)).IsPairing := by
    rw [hξ_eq, Finpartition.isPairing_iff]; intro C hC
    by_cases hCB : C = {⟨i, by omega⟩, ⟨i + 1, hi⟩}
    · rw [hCB, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; simp at this)]
    · obtain ⟨e, he⟩ := ξ.nonempty_of_mem_parts hC
      have he_notB : e ∉ ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) :=
        Finset.disjoint_left.1 (ξ.disjoint hC hB hCB) he
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at he_notB
      obtain ⟨x, rfl⟩ := exists_skipPairEmb_eq i hi he_notB
      rw [← ξ.part_eq_of_mem hC he, ← image_part_contractEdgePartition ξ i hi hB x,
        Finset.card_image_of_injective _ (skipPairEmb i).injective,
        Finpartition.isPairing_iff_part.1 (hξ' ▸ (isPairing_inducedEdgePartition_iff _).2 hπ'_0.2)
          x (mem_univ x)]
  have hdep_card : (depClasses (T.quotient π)).card = (depClasses (T'.quotient π')).card + 1 := by
    have h1 := hpair_ξ.card_eq_two_mul
    have h2 := ((isPairing_inducedEdgePartition_iff _).2 hπ'_0.2).card_eq_two_mul
    simp only [card_parts_inducedEdgePartition, Finset.card_univ, Fintype.card_fin] at h1 h2; omega
  dsimp only
  rw [isContributingPartition_iff]
  refine ⟨⟨?_, (isPairing_inducedEdgePartition_iff _).1 hpair_ξ⟩, hξ_eq, hglue⟩
  have h0 := hπ'_0.1
  have hV' : (π.parts.card : ℤ) = π'.parts.card + k := by exact_mod_cast hV_card
  have hE' : ((depClasses (T.quotient π)).card : ℤ) = (depClasses (T'.quotient π')).card + 1 := by
    exact_mod_cast hdep_card
  nlinarith

/-- Fixed-noncrossing-pairing contraction bijection (`\label{LoomLemma}`, combinatorial core):
for $k \ge 1$, $m \ge 1$, and a partition $\xi$ of $\mathrm{Fin}\,(m + 2)$ whose first adjacent
pair block is $B = \{i, i + 1\}$, contributing partitions $\pi$ realizing $\xi$ biject with pairs
$(\eta, \pi')$ of a matching twist $\eta \in \mathfrak{S}_k$ and a contributing partition $\pi'$
of the contracted strip realizing `contractEdgePartition ξ i`. -/
noncomputable def contributingPartition_pairingEquiv {k m : ℕ} [NeZero m] (hk : 1 ≤ k)
    (σ : Fin (m + 2) → Equiv.Perm (Fin (2 * k))) (ε : Fin (m + 2) → Bool)
    (ξ : Finpartition (Finset.univ : Finset (Fin (m + 2))))
    (i : ℕ) (hi : i + 1 < m + 2)
    (hB : ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 2))) ∈ ξ.parts)
    (hmin : ∀ j : ℕ, (hj : j + 1 < m + 2) →
      ({⟨j, by omega⟩, ⟨j + 1, hj⟩} : Finset (Fin (m + 2))) ∈ ξ.parts → i ≤ j) :
    {π : Finpartition (Finset.univ : Finset (Fin k × Fin (m + 2))) //
        IsContributingPartition (stripHypergraph k (m + 2) σ ε) π ∧
          inducedEdgePartition ((stripHypergraph k (m + 2) σ ε).quotient π) = ξ} ≃
      Σ η : {η : Equiv.Perm (Fin k) //
          pairTwistMatch k (σ ⟨i, by omega⟩) (ε ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) (ε ⟨i + 1, hi⟩) η},
        {π' : Finpartition (Finset.univ : Finset (Fin k × Fin m)) //
          IsContributingPartition
              (stripHypergraph k m (contractPerm σ ε i η.1) (contractAdj ε i)) π' ∧
            inducedEdgePartition
                ((stripHypergraph k m (contractPerm σ ε i η.1) (contractAdj ε i)).quotient π') =
              contractEdgePartition ξ i} where
  toFun π :=
    have hb_eq : firstBacktrack hk σ ε π.1 π.2.1 = ⟨i + 1, hi⟩ :=
      firstBacktrack_eq_of_first_adjacent_block hk π.2.1 i hi
        (by rw [π.2.2]; exact hB) (fun j hj h ↦ hmin j hj (by rwa [← π.2.2]))
    let η := firstBacktrackTwist hk σ ε π.1 π.2.1
    have hmatch : pairTwistMatch k (σ ⟨i, by omega⟩) (ε ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩)
        (ε ⟨i + 1, hi⟩) η := by simpa [hb_eq] using firstBacktrackTwist_pairTwistMatch hk π.2.1
    have hc := firstBacktrack_col_props hk π.2.1 i hi hb_eq
    have hct := contract_isContributingPartition π.2.1 i hi η hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    ⟨⟨η, hmatch⟩, ⟨contractVertPart π.1 i, hct.1, by rw [hct.2, π.2.2]⟩⟩
  invFun p :=
    let h := expand_isContributingPartition hk ξ i hi hB p.1.2 p.2.2.1 p.2.2.2
    ⟨expandVertPart p.2.1 i hi p.1.1, h.1, h.2.1⟩
  left_inv π := by
    apply Subtype.ext
    have hb_eq : firstBacktrack hk σ ε π.1 π.2.1 = ⟨i + 1, hi⟩ :=
      firstBacktrack_eq_of_first_adjacent_block hk π.2.1 i hi
        (by rw [π.2.2]; exact hB) (fun j hj h ↦ hmin j hj (by rwa [← π.2.2]))
    have hc := firstBacktrack_col_props hk π.2.1 i hi hb_eq
    exact expandVertPart_contractVertPart π.1 i hi _ hc.2.1 hc.2.2.1 hc.2.2.2
  right_inv p := by
    obtain ⟨⟨η, hmatch⟩, ⟨π', hπ', hξ'⟩⟩ := p
    have hexp := expand_isContributingPartition hk ξ i hi hB hmatch hπ' hξ'
    set π := expandVertPart π' i hi η
    have hb_eq : firstBacktrack hk σ ε π hexp.1 = ⟨i + 1, hi⟩ :=
      firstBacktrack_eq_of_first_adjacent_block hk hexp.1 i hi
        (by rw [hexp.2.1]; exact hB) (fun j hj h ↦ hmin j hj (by rwa [← hexp.2.1]))
    have hη_eq : firstBacktrackTwist hk σ ε π hexp.1 = η :=
      (firstBacktrack_pairs_pred hk hexp.1).2.2.1.unique (firstBacktrackTwist_spec hk hexp.1)
        (fun r ↦ by simpa [hb_eq] using hexp.2.2 r)
    let P : {η₀ : Equiv.Perm (Fin k) //
        pairTwistMatch k (σ ⟨i, by omega⟩) (ε ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) (ε ⟨i + 1, hi⟩) η₀} →
        Finpartition (Finset.univ : Finset (Fin k × Fin m)) → Prop := fun η₀ π₀ ↦
      IsContributingPartition (stripHypergraph k m (contractPerm σ ε i η₀.1) (contractAdj ε i)) π₀ ∧
        inducedEdgePartition
            ((stripHypergraph k m (contractPerm σ ε i η₀.1) (contractAdj ε i)).quotient π₀) =
          contractEdgePartition ξ i
    have hsigma : ∀ (a₁ a₂ : {η₀ : Equiv.Perm (Fin k) //
          pairTwistMatch k (σ ⟨i, by omega⟩) (ε ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) (ε ⟨i + 1, hi⟩) η₀})
        (b₁ : {π₀ // P a₁ π₀}) (b₂ : {π₀ // P a₂ π₀}),
        a₁.1 = a₂.1 → b₁.1 = b₂.1 → (⟨a₁, b₁⟩ : Σ a, {π₀ // P a π₀}) = ⟨a₂, b₂⟩ := by
      rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ rfl rfl
      cases Subsingleton.elim ha₁ ha₂; cases Subsingleton.elim hb₁ hb₂; rfl
    exact hsigma _ _ _ _ hη_eq (contractVertPart_expandVertPart π' i hi η)

end ContractionEquivalence

end Papers.arxiv_2307_11439
