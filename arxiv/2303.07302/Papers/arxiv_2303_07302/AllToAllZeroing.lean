module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.Defs

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Steinitz Completion, Kőnig Lower-Block Synthesis, and Maslov–Yang Decomposition

This module provides the three core linear-algebraic and graph-theoretic building blocks for
Section 4.3 (`main.tex:1088-1155`):

## Main results

- `exists_depth_one_top_unit`: depth-1 Steinitz rank completion making the top `p × p` block
  invertible (`main.tex:1099`).
- `exists_bipartite_lower_circuit`: Kőnig bipartite-matching synthesis of
  `Matrix.fromBlocks 1 0 B 1` in depth at most the maximum row/column Hamming weight
  (`main.tex:1106`), reusing `TauCeti.Combinatorics.Graph.Matching.EdgeColoring`.
- `exists_balanced_rank2_decomp`: Maslov–Yang row/column flip minimization decomposing `B` into a
  `≤ ⌊p / 2⌋`-sparse matrix `B'` plus a rank-2 matrix `1 · v₁ᵀ + v₂ · 1ᵀ` (`main.tex:1111-1114`).
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Helper Algebra over `ZMod 2` -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private theorem zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (zero_ne_one h).elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

private theorem zmod2_add_one_eq_one_iff (x : ZMod 2) : x + 1 = 1 ↔ x = 0 := by
  fin_cases x
  · exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ (by decide : (1 : ZMod 2) + 1 ≠ 1) h |>.elim,
      fun h ↦ (one_ne_zero h).elim⟩

private theorem exists_max_card_finset {α : Type*} [Finite α]
    (P : Finset α → Prop) (h0 : P ∅) :
    ∃ S : Finset α, P S ∧ ∀ T : Finset α, P T → T.card ≤ S.card := by
  have := Fintype.ofFinite α
  classical
  let cand : Finset (Finset α) := Finset.univ.filter P
  have hne : cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cand Finset.card hne
  exact ⟨S, (Finset.mem_filter.mp hS_mem).2,
    fun T hT ↦ hS_max T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩

/-! ## Depth-1 Steinitz Rank-Completion Lemma -/

private theorem isUnit_of_linearIndependent_rows {p : ℕ}
    {A : Matrix (Fin p) (Fin p) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin p ↦ fun j : Fin p ↦ A i j)) :
    IsUnit A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinj : Function.Injective A.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hsum : ∑ i : Fin p, v i • (fun j : Fin p ↦ A i j) = 0 := by
      ext j
      have hj := congrFun hv j
      change (∑ i : Fin p, A i j * v i) = 0 at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hv0 := Fintype.linearIndependent_iff.mp hli v hsum
    ext i
    exact hv0 i
  have hunitT : IsUnit A.transpose := by
    have hsurj : Function.Surjective A.transpose.mulVecLin :=
      (LinearMap.injective_iff_surjective (f := A.transpose.mulVecLin)).mp hinj
    let e := LinearEquiv.ofBijective A.transpose.mulVecLin ⟨hinj, hsurj⟩
    let B : Matrix (Fin p) (Fin p) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have h1 : A.transpose * B = 1 := by
      ext i j
      have h := congrFun (e.apply_symm_apply (Pi.single j 1)) i
      change (A.transpose.mulVec (e.symm (Pi.single j 1))) i =
        (Pi.single j (1 : ZMod 2) : Fin p → ZMod 2) i at h
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply,
        Pi.single_apply, Matrix.one_apply] using h
    have h2 : B * A.transpose = 1 := by
      ext i j
      have h := congrFun (e.symm_apply_apply (Pi.single j 1)) i
      have hcol : e (Pi.single j 1) = fun k ↦ A.transpose k j := by
        ext k
        change (A.transpose.mulVec (Pi.single j 1)) k = A.transpose k j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol] at h
      have hlin : e.symm (fun k ↦ A.transpose k j) = B.mulVec (fun k ↦ A.transpose k j) := by
        change e.symm.toLinearMap _ = (Matrix.toLin' B) _
        simp [B]
      rw [hlin] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
        Matrix.one_apply] using h
    exact ⟨⟨A.transpose, B, h1, h2⟩, rfl⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hunitT

private theorem span_rows_eq_top_of_rank_eq {p : ℕ}
    {B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2)} (hB : B.rank = p) :
    Submodule.span (ZMod 2) (Set.range fun x : Fin p ⊕ Fin p ↦ fun j : Fin p ↦ B x j) = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hBT : B.transpose.rank = p := (Matrix.rank_transpose B).trans hB
  have hrange : LinearMap.range B.transpose.mulVecLin =
      Submodule.span (ZMod 2) (Set.range fun x : Fin p ⊕ Fin p ↦ fun j : Fin p ↦ B x j) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : B.transpose.mulVec v = ∑ x : Fin p ⊕ Fin p, v x • (fun j : Fin p ↦ B x j) := by
        ext j
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [Matrix.mulVecLin_apply, hv]
      exact Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine ⟨Pi.single x (1 : ZMod 2), ?_⟩
      ext j
      change (∑ y : Fin p ⊕ Fin p, B y j * (Pi.single x (1 : ZMod 2) : Fin p ⊕ Fin p → ZMod 2) y) =
        B x j
      simp [Pi.single_apply]
  rw [← hrange]
  have hfin : Module.finrank (ZMod 2) (LinearMap.range B.transpose.mulVecLin) =
      Module.finrank (ZMod 2) (Fin p → ZMod 2) := by
    rw [Module.finrank_fin_fun]
    exact hBT
  exact Submodule.eq_top_of_finrank_eq hfin

private theorem linearIndependent_insert_finset {α : Type*} [DecidableEq α]
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : α → V} {S : Finset α} {a : α} (ha : a ∉ S)
    (hS : LinearIndependent (ZMod 2) (fun x : S ↦ f x.1))
    (hnot : f a ∉ Submodule.span (ZMod 2) (Set.range fun x : S ↦ f x.1)) :
    LinearIndependent (ZMod 2) (fun x : (insert a S : Finset α) ↦ f x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : ∑ x : (insert a S : Finset α), c x • f x.1 =
      c ⟨a, Finset.mem_insert_self a S⟩ • f a +
        ∑ x : S, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
    have h1 : (∑ x : (insert a S : Finset α), c x • f x.1) =
        ∑ x ∈ (insert a S : Finset α).attach, c x • f x.1 := rfl
    rw [h1]
    have h2 : ∑ x ∈ (insert a S : Finset α).attach, c x • f x.1 =
        ∑ x ∈ insert a S, if hx : x ∈ insert a S then c ⟨x, hx⟩ • f x else 0 := by
      rw [← Finset.sum_attach (insert a S)]
      refine Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
    rw [h2, Finset.sum_insert ha]
    simp only [Finset.mem_insert_self, ↓reduceDIte]
    congr 1
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Finset.mem_insert_of_mem x.2]
  have hca : c ⟨a, Finset.mem_insert_self a S⟩ = 0 := by
    by_contra hne
    have h1 : c ⟨a, Finset.mem_insert_self a S⟩ = 1 := (zmod2_ne_zero_iff _).mp hne
    rw [hsplit, h1, one_smul] at hc
    have hdbl : ∀ v : V, v + v = 0 := fun v ↦ by
      have h2 : (1 + 1 : ZMod 2) • v = 0 := by simp [zmod2_add_self]
      rwa [add_smul, one_smul] at h2
    have hfa : f a = ∑ x : S, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
      have hadd := congrArg
        (fun v ↦ v + ∑ x : S, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1) hc
      rw [add_assoc, hdbl, add_zero, zero_add] at hadd
      exact hadd
    apply hnot
    rw [hfa]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have hS_sum : ∑ x : S, c ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 = 0 := by
    rw [hsplit, hca, zero_smul, zero_add] at hc
    exact hc
  have hS0 := Fintype.linearIndependent_iff.mp hS _ hS_sum
  rintro ⟨x, hx⟩
  rcases Finset.mem_insert.mp hx with rfl | hxS
  · exact hca
  · exact hS0 ⟨x, hxS⟩

/-- **Depth-1 Steinitz rank completion (`main.tex:1099`)**: for any full-rank `2p × p` binary
matrix `B`, there exists a depth-1 layer of `Sum.inr → Sum.inl` CNOT gates making the top `p × p`
block of `L.toMatrix * B` invertible. -/
theorem exists_depth_one_top_unit {p : ℕ}
    (B : Matrix (Fin p ⊕ Fin p) (Fin p) (ZMod 2)) (hB : B.rank = p) :
    ∃ L : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)),
      IsUnit (Matrix.of fun a j : Fin p ↦ (L.toMatrix * B) (Sum.inl a) j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let row : Fin p ⊕ Fin p → (Fin p → ZMod 2) := fun x j ↦ B x j
  -- Step 1: pick a maximal linearly independent subset `I` of top rows.
  obtain ⟨I, hI_li, hI_max⟩ := exists_max_card_finset
    (fun S : Finset (Fin p) ↦ LinearIndependent (ZMod 2) (fun x : S ↦ row (Sum.inl x.1)))
    linearIndependent_empty_type
  have hI_span : ∀ a : Fin p,
      row (Sum.inl a) ∈ Submodule.span (ZMod 2) (Set.range fun x : I ↦ row (Sum.inl x.1)) := by
    intro a
    by_cases ha : a ∈ I
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · by_contra hnot
      have hli' := linearIndependent_insert_finset (f := fun b ↦ row (Sum.inl b)) ha hI_li hnot
      have hle := hI_max (insert a I) hli'
      rw [Finset.card_insert_of_notMem ha] at hle
      omega
  -- Step 2: extend `I.map inl` by a maximal subset `J.map inr` of bottom rows.
  let inlEmb : Fin p ↪ Fin p ⊕ Fin p := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin p ↪ Fin p ⊕ Fin p := ⟨Sum.inr, Sum.inr_injective⟩
  let baseI : Finset (Fin p ⊕ Fin p) := I.map inlEmb
  have hbaseI_li : LinearIndependent (ZMod 2) (fun x : baseI ↦ row x.1) := by
    let eI : I ≃ baseI :=
      { toFun := fun x ↦ ⟨Sum.inl x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦
          ⟨Classical.choose (Finset.mem_map.mp y.2),
            (Classical.choose_spec (Finset.mem_map.mp y.2)).1⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          have h := (Classical.choose_spec
            (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩ : Sum.inl x.1 ∈ baseI))).2
          exact Sum.inl_injective h
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp y.2)).2 }
    have hcomp : (fun x : I ↦ row (Sum.inl x.1)) = (fun y : baseI ↦ row y.1) ∘ eI := rfl
    rw [hcomp] at hI_li
    exact (linearIndependent_equiv eI).mp hI_li
  obtain ⟨J, hIJ_li, hJ_max⟩ := exists_max_card_finset
    (fun T : Finset (Fin p) ↦
      LinearIndependent (ZMod 2) (fun x : (baseI ∪ T.map inrEmb : Finset _) ↦ row x.1))
    (by
      let e0 : (baseI ∪ (∅ : Finset (Fin p)).map inrEmb : Finset _) ≃ baseI :=
        Equiv.subtypeEquivRight fun z ↦ by simp
      exact hbaseI_li.comp e0 e0.injective)
  let fullIJ : Finset (Fin p ⊕ Fin p) := baseI ∪ J.map inrEmb
  have hIJ_disj : Disjoint baseI (J.map inrEmb) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, hb⟩
    simp [inlEmb, inrEmb] at hb
  have hIJ_span : Submodule.span (ZMod 2) (Set.range fun x : fullIJ ↦ row x.1) = ⊤ := by
    rw [← span_rows_eq_top_of_rank_eq hB]
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x | b, rfl⟩
      · have hsub : Set.range (fun y : I ↦ row (Sum.inl y.1)) ⊆
            Set.range (fun y : fullIJ ↦ row y.1) := by
          rintro _ ⟨y, rfl⟩
          exact ⟨⟨Sum.inl y.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)⟩, rfl⟩
        exact Submodule.span_mono hsub (hI_span x)
      · by_cases hb : b ∈ J
        · exact Submodule.subset_span
            ⟨⟨Sum.inr b, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, hb, rfl⟩)⟩, rfl⟩
        · by_contra hnot
          have hnot_mem : Sum.inr b ∉ fullIJ := by
            intro hm
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · rcases Finset.mem_map.mp hm1 with ⟨_, _, h⟩; simp [inlEmb] at h
            · rcases Finset.mem_map.mp hm2 with ⟨b', hb', h⟩
              exact hb (Sum.inr_injective h ▸ hb')
          have hli' := linearIndependent_insert_finset (f := row) hnot_mem hIJ_li hnot
          have heq : insert (Sum.inr b) fullIJ = baseI ∪ (insert b J).map inrEmb := by
            ext z
            simp only [fullIJ, Finset.mem_insert, Finset.mem_union, Finset.mem_map, inrEmb,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro (rfl | h | ⟨y, hy, rfl⟩)
              · exact Or.inr ⟨b, Or.inl rfl, rfl⟩
              · exact Or.inl h
              · exact Or.inr ⟨y, Or.inr hy, rfl⟩
            · rintro (h | ⟨y, rfl | hy, rfl⟩)
              · exact Or.inr (Or.inl h)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
          let eSet : (baseI ∪ (insert b J).map inrEmb : Finset _) ≃
              (insert (Sum.inr b) fullIJ : Finset _) :=
            Equiv.subtypeEquivRight fun z ↦ by rw [heq]
          have hle := hJ_max (insert b J) (hli'.comp eSet eSet.injective)
          rw [Finset.card_insert_of_notMem hb] at hle
          omega
  -- Step 3: `I.card + J.card = p`, so `Iᶜ ≃ J`.
  let bas : Module.Basis fullIJ (ZMod 2) (Fin p → ZMod 2) :=
    Module.Basis.mk hIJ_li (le_of_eq hIJ_span.symm)
  have hcard_full : fullIJ.card = p := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  have hcard_sum : I.card + J.card = p := by
    calc I.card + J.card = baseI.card + (J.map inrEmb).card := by simp [baseI]
      _ = fullIJ.card := (Finset.card_union_of_disjoint hIJ_disj).symm
      _ = p := hcard_full
  have hcard_compl : (Iᶜ : Finset (Fin p)).card = J.card := by
    have hc := Finset.card_compl I
    rw [Fintype.card_fin] at hc
    omega
  let e : (Iᶜ : Finset (Fin p)) ≃ J :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_compl])
  -- Step 4: build depth-1 layer pairing each `a ∈ Iᶜ` with `e a ∈ J`.
  let mkGate : {a : Fin p // a ∈ (Iᶜ : Finset (Fin p))} →
      CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p)) :=
    fun a ↦ { ctrl := Sum.inr (e a).1, tgt := Sum.inl a.1, adj := Sum.inr_ne_inl }
  let gates : List (CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p))) :=
    (Iᶜ : Finset (Fin p)).attach.toList.map mkGate
  have hdisj_gates : gates.Pairwise CNOTGate.Disjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem fun {a b} _ _ hab ↦ ?_
    refine (CNOTGate.disjoint_iff_support ..).mpr ?_
    rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
    intro v hv1 hv2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hab (e.injective (Subtype.ext (Sum.inr_injective h)))
    · simp [mkGate] at h
    · simp [mkGate] at h
    · exact hab (Subtype.ext (Sum.inl_injective h))
  let L : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)) := ⟨gates, hdisj_gates⟩
  refine ⟨L, isUnit_of_linearIndependent_rows ?_⟩
  have hrow_in : ∀ a (ha : a ∈ I),
      (fun j : Fin p ↦ (L.toMatrix * B) (Sum.inl a) j) = row (Sum.inl a) := by
    intro a ha
    ext j
    refine CNOTLayer.toMatrix_mul_apply_of_not_tgt L B (Sum.inl a) j fun g hg heq ↦ ?_
    simp only [L, gates, List.mem_map] at hg
    rcases hg with ⟨b, _, rfl⟩
    exact (Finset.mem_compl.mp b.2) ((Sum.inl_injective heq) ▸ ha)
  have hrow_out : ∀ a (ha : a ∈ (Iᶜ : Finset (Fin p))),
      (fun j : Fin p ↦ (L.toMatrix * B) (Sum.inl a) j) =
        row (Sum.inl a) + row (Sum.inr (e ⟨a, ha⟩).1) := by
    intro a ha
    ext j
    have hg_mem : mkGate ⟨a, ha⟩ ∈ L.gates :=
      List.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    exact CNOTLayer.toMatrix_mul_apply_of_mem L B hg_mem j
  -- Prove the new top rows are linearly independent.
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpart : ∑ a : Fin p, c a • (fun j : Fin p ↦ (L.toMatrix * B) (Sum.inl a) j) =
      (∑ a : I, c a.1 • row (Sum.inl a.1)) +
      (∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inl a.1)) +
      (∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inr (e a).1)) := by
    have huniv : (Finset.univ : Finset (Fin p)) = I ∪ Iᶜ := (Finset.union_compl I).symm
    rw [huniv, Finset.sum_union disjoint_compl_right]
    have h1 : ∑ a ∈ I, c a • (fun j : Fin p ↦ (L.toMatrix * B) (Sum.inl a) j) =
        ∑ a : I, c a.1 • row (Sum.inl a.1) := by
      rw [← Finset.sum_attach I]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [hrow_in a.1 a.2]
    have h2 : ∑ a ∈ Iᶜ, c a • (fun j : Fin p ↦ (L.toMatrix * B) (Sum.inl a) j) =
        (∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inl a.1)) +
        (∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inr (e a).1)) := by
      rw [← Finset.sum_attach (Iᶜ : Finset (Fin p)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [hrow_out a.1 a.2, smul_add]
    rw [h1, h2, add_assoc]
  simp only [Matrix.of_apply] at hc
  rw [hpart] at hc
  have hmem_span :
      (∑ a : I, c a.1 • row (Sum.inl a.1)) +
        (∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inl a.1)) ∈
      Submodule.span (ZMod 2) (Set.range fun x : I ↦ row (Sum.inl x.1)) :=
    Submodule.add_mem _
      (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
      (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hI_span a.1))
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  rcases hmem_span with ⟨d, hd⟩
  rw [← hd] at hc
  let coeff : fullIJ → ZMod 2 := fun x ↦
    match x.1 with
    | Sum.inl a => if ha : a ∈ I then d ⟨a, ha⟩ else 0
    | Sum.inr b => if hb : b ∈ J then c (e.symm ⟨b, hb⟩).1 else 0
  have hfull_zero : ∑ x : fullIJ, coeff x • row x.1 = 0 := by
    have hsplit_full : ∑ x : fullIJ, coeff x • row x.1 =
        (∑ x : baseI, coeff ⟨x.1, Finset.mem_union_left _ x.2⟩ • row x.1) +
        (∑ x : (J.map inrEmb), coeff ⟨x.1, Finset.mem_union_right _ x.2⟩ • row x.1) := by
      have h1 : (∑ x : fullIJ, coeff x • row x.1) =
          ∑ x ∈ fullIJ, if hx : x ∈ fullIJ then coeff ⟨x, hx⟩ • row x else 0 := by
        rw [← Finset.sum_attach fullIJ]
        refine Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
      rw [h1, Finset.sum_union hIJ_disj]
      congr 1
      · rw [← Finset.sum_attach baseI]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : x.1 ∈ fullIJ := Finset.mem_union_left _ x.2
        simp [hx]
      · rw [← Finset.sum_attach (J.map inrEmb)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx : x.1 ∈ fullIJ := Finset.mem_union_right _ x.2
        simp [hx]
    rw [hsplit_full]
    have hL : ∑ x : baseI, coeff ⟨x.1, Finset.mem_union_left _ x.2⟩ • row x.1 =
        ∑ a : I, d a • row (Sum.inl a.1) := by
      symm
      refine Finset.sum_bij
        (fun (a : I) _ ↦ (⟨Sum.inl a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩ : baseI))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
        (fun y _ ↦ by
          rcases Finset.mem_map.mp y.2 with ⟨a, ha, hay⟩
          exact ⟨⟨a, ha⟩, Finset.mem_univ _, Subtype.ext hay⟩)
        (fun a _ ↦ by simp [coeff, a.2])
    have hR : ∑ x : (J.map inrEmb), coeff ⟨x.1, Finset.mem_union_right _ x.2⟩ • row x.1 =
        ∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inr (e a).1) := by
      symm
      refine Finset.sum_bij
        (fun (a : (Iᶜ : Finset (Fin p))) _ ↦
          (⟨Sum.inr (e a).1, Finset.mem_map.mpr ⟨(e a).1, (e a).2, rfl⟩⟩ : (J.map inrEmb)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ e.injective (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))))
        (fun y _ ↦ by
          rcases Finset.mem_map.mp y.2 with ⟨b, hb, hby⟩
          refine ⟨e.symm ⟨b, hb⟩, Finset.mem_univ _, ?_⟩
          apply Subtype.ext; simpa [inrEmb] using hby)
        (fun a _ ↦ by simp [coeff, (e a).2])
    rw [hL, hR]
    exact hc
  have hcoeff0 := Fintype.linearIndependent_iff.mp hIJ_li coeff hfull_zero
  have hc_compl : ∀ a : (Iᶜ : Finset (Fin p)), c a.1 = 0 := fun a ↦ by
    have h0 := hcoeff0 ⟨Sum.inr (e a).1,
      Finset.mem_union_right _ (Finset.mem_map.mpr ⟨(e a).1, (e a).2, rfl⟩)⟩
    simpa [coeff, (e a).2] using h0
  have hd_zero : ∀ a : I, d a = 0 := fun a ↦ by
    have h0 := hcoeff0 ⟨Sum.inl a.1,
      Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩
    simpa [coeff, a.2] using h0
  have hI_sum0 : ∑ a : I, c a.1 • row (Sum.inl a.1) = 0 := by
    have hcompl0 : ∑ a : (Iᶜ : Finset (Fin p)), c a.1 • row (Sum.inl a.1) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [hc_compl a, zero_smul]
    have hd0 : ∑ a : I, d a • row (Sum.inl a.1) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [hd_zero a, zero_smul]
    rw [hcompl0, add_zero] at hd
    rw [← hd, hd0]
  have hc_I := Fintype.linearIndependent_iff.mp hI_li (fun a : I ↦ c a.1) hI_sum0
  intro a
  by_cases ha : a ∈ I
  · exact hc_I ⟨a, ha⟩
  · exact hc_compl ⟨a, Finset.mem_compl.mpr ha⟩

/-! ## Kőnig Bipartite-Matching Lower-Block Synthesis -/

private def bipartiteMatrixGraph {p : ℕ} (B : Matrix (Fin p) (Fin p) (ZMod 2)) :
    SimpleGraph (Fin p ⊕ Fin p) where
  Adj u v :=
    match u, v with
    | Sum.inl j, Sum.inr i => B i j = 1
    | Sum.inr i, Sum.inl j => B i j = 1
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact h⟩

private theorem bipartiteMatrixGraph_isBipartite {p : ℕ}
    (B : Matrix (Fin p) (Fin p) (ZMod 2)) :
    (bipartiteMatrixGraph B).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  rintro (a | a) (b | b) h
  · exact False.elim h
  · exact zero_ne_one
  · exact one_ne_zero
  · exact False.elim h

private theorem bipartiteMatrixGraph_maxDegree_le {p k : ℕ}
    (B : Matrix (Fin p) (Fin p) (ZMod 2)) [DecidableRel (bipartiteMatrixGraph B).Adj]
    (hrow : ∀ i : Fin p, (Finset.univ.filter fun j : Fin p ↦ B i j = 1).card ≤ k)
    (hcol : ∀ j : Fin p, (Finset.univ.filter fun i : Fin p ↦ B i j = 1).card ≤ k) :
    (bipartiteMatrixGraph B).maxDegree ≤ k := by
  have hdeg_le : ∀ v : Fin p ⊕ Fin p, (bipartiteMatrixGraph B).degree v ≤ k := by
    rintro (j | i)
    · have hdeg : (bipartiteMatrixGraph B).degree (Sum.inl j) =
          (Finset.univ.filter fun i : Fin p ↦ B i j = 1).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v _ ↦ match v with | Sum.inr i => i | Sum.inl _ => j) ?_ ?_ ?_
        · rintro (a | i) hv
          · rw [SimpleGraph.mem_neighborFinset] at hv; exact False.elim hv
          · rw [SimpleGraph.mem_neighborFinset] at hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        · rintro (a | i₁) hv1 (b | i₂) hv2 heq
          · rw [SimpleGraph.mem_neighborFinset] at hv1; exact False.elim hv1
          · rw [SimpleGraph.mem_neighborFinset] at hv1; exact False.elim hv1
          · rw [SimpleGraph.mem_neighborFinset] at hv2; exact False.elim hv2
          · exact congrArg Sum.inr heq
        · intro i hi
          refine ⟨Sum.inr i, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hi).2
      rw [hdeg]
      exact hcol j
    · have hdeg : (bipartiteMatrixGraph B).degree (Sum.inr i) =
          (Finset.univ.filter fun j : Fin p ↦ B i j = 1).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v _ ↦ match v with | Sum.inl j => j | Sum.inr _ => i) ?_ ?_ ?_
        · rintro (j | a) hv
          · rw [SimpleGraph.mem_neighborFinset] at hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          · rw [SimpleGraph.mem_neighborFinset] at hv; exact False.elim hv
        · rintro (j₁ | a) hv1 (j₂ | b) hv2 heq
          · exact congrArg Sum.inl heq
          · rw [SimpleGraph.mem_neighborFinset] at hv2; exact False.elim hv2
          · rw [SimpleGraph.mem_neighborFinset] at hv1; exact False.elim hv1
          · rw [SimpleGraph.mem_neighborFinset] at hv1; exact False.elim hv1
        · intro j hj
          refine ⟨Sum.inl j, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hj).2
      rw [hdeg]
      exact hrow i
  cases isEmpty_or_nonempty (Fin p ⊕ Fin p) with
  | inl => simp
  | inr =>
    obtain ⟨v, hv⟩ := (bipartiteMatrixGraph B).exists_maximal_degree_vertex
    rw [hv]
    exact hdeg_le v

theorem fromBlocks_lower_mul {p : ℕ} (X Y : Matrix (Fin p) (Fin p) (ZMod 2)) :
    Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 X
        (1 : Matrix (Fin p) (Fin p) (ZMod 2)) *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 Y
        (1 : Matrix (Fin p) (Fin p) (ZMod 2)) =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (X + Y)
        (1 : Matrix (Fin p) (Fin p) (ZMod 2)) := by
  rw [Matrix.fromBlocks_multiply]
  simp [add_comm]

private def foldLayers {V : Type*} {G : SimpleGraph V} :
    List (CNOTLayer G) → CNOTCircuit G
  | [] => CNOTCircuit.empty
  | L :: Ls => (CNOTCircuit.singleLayer L).append (foldLayers Ls)

private theorem depth_foldLayers {V : Type*} {G : SimpleGraph V} (Ls : List (CNOTLayer G)) :
    (foldLayers Ls).depth = Ls.length := by
  induction Ls with
  | nil => simp [foldLayers, CNOTCircuit.depth_empty]
  | cons L tl ih =>
    simp [foldLayers, CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer, ih, Nat.add_comm]

/-- **Kőnig bipartite-matching synthesis (`main.tex:1106`)**: if every row and column of `B` has
at most `k` ones, then `Matrix.fromBlocks 1 0 B 1` can be implemented by a CNOT circuit on `⊤` of
depth at most `k`. -/
theorem exists_bipartite_lower_circuit {p k : ℕ}
    (B : Matrix (Fin p) (Fin p) (ZMod 2))
    (hrow : ∀ i : Fin p, (Finset.univ.filter fun j : Fin p ↦ B i j = 1).card ≤ k)
    (hcol : ∀ j : Fin p, (Finset.univ.filter fun i : Fin p ↦ B i j = 1).card ≤ k) :
    ∃ C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)),
      C.depth ≤ k ∧
      C.toMatrix = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 B 1 := by
  classical
  have hBip := bipartiteMatrixGraph_isBipartite B
  have hdeg := bipartiteMatrixGraph_maxDegree_le B hrow hcol
  obtain ⟨col⟩ := (hBip.edgeColorable_iff_maxDegree_le).mpr hdeg
  let colorEdges (r : Fin k) : Finset (Fin p × Fin p) :=
    Finset.univ.filter fun e ↦ ∃ h : B e.1 e.2 = 1, col ⟨s(Sum.inl e.2, Sum.inr e.1), h⟩ = r
  let mkGate (e : Fin p × Fin p) : CNOTGate (⊤ : SimpleGraph (Fin p ⊕ Fin p)) :=
    { ctrl := Sum.inl e.2, tgt := Sum.inr e.1, adj := Sum.inl_ne_inr }
  have hdisj (r : Fin k) : ((colorEdges r).toList.map mkGate).Pairwise CNOTGate.Disjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem
      fun {e₁ e₂} h1 h2 hne ↦ ?_
    rw [Finset.mem_toList] at h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hb1, hc1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hb2, hc2⟩
    have hedge_ne : (⟨s(Sum.inl e₁.2, Sum.inr e₁.1), hb1⟩ : (bipartiteMatrixGraph B).edgeSet) ≠
        ⟨s(Sum.inl e₂.2, Sum.inr e₂.1), hb2⟩ := by
      intro heq
      have hs := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h2eq, h1eq⟩ | ⟨hbad, _⟩
      · exact hne (Prod.ext (Sum.inr_injective h1eq) (Sum.inl_injective h2eq))
      · cases hbad
    refine (CNOTGate.disjoint_iff_support ..).mpr ?_
    rw [CNOTGate.support_eq, CNOTGate.support_eq, Set.disjoint_left]
    intro v hv1 hv2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · change Sum.inl e₁.2 = Sum.inl e₂.2 at h
      have hmem2 : Sum.inl e₁.2 ∈ (⟨s(Sum.inl e₂.2, Sum.inr e₂.1), hb2⟩ :
          (bipartiteMatrixGraph B).edgeSet).val := by
        rw [h]; exact Sym2.mem_mk_left _ _
      exact SimpleGraph.EdgeColoring.ne_of_mem col hedge_ne (Sym2.mem_mk_left _ _)
        hmem2 (hc1.trans hc2.symm)
    · simp [mkGate] at h
    · simp [mkGate] at h
    · change Sum.inr e₁.1 = Sum.inr e₂.1 at h
      have hmem2 : Sum.inr e₁.1 ∈ (⟨s(Sum.inl e₂.2, Sum.inr e₂.1), hb2⟩ :
          (bipartiteMatrixGraph B).edgeSet).val := by
        rw [h]; exact Sym2.mem_mk_right _ _
      exact SimpleGraph.EdgeColoring.ne_of_mem col hedge_ne (Sym2.mem_mk_right _ _)
        hmem2 (hc1.trans hc2.symm)
  let layer (r : Fin k) : CNOTLayer (⊤ : SimpleGraph (Fin p ⊕ Fin p)) :=
    ⟨(colorEdges r).toList.map mkGate, hdisj r⟩
  let matR (r : Fin k) : Matrix (Fin p) (Fin p) (ZMod 2) :=
    Matrix.of fun i j ↦ if (i, j) ∈ colorEdges r then 1 else 0
  have hlayer_mat (r : Fin k) :
      (layer r).toMatrix =
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (matR r) 1 := by
    let I : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) (ZMod 2) := 1
    have hmul : (layer r).toMatrix * I =
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 (matR r) 1 := by
      ext (a | i) (b | j)
      · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt (layer r) I (Sum.inl a) (Sum.inl b)
          (fun g hg heq ↦ by
            simp only [layer, List.mem_map] at hg
            rcases hg with ⟨e, _, rfl⟩; simp [mkGate] at heq)
        simpa [I, Matrix.one_apply] using h
      · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt (layer r) I (Sum.inl a) (Sum.inr j)
          (fun g hg heq ↦ by
            simp only [layer, List.mem_map] at hg
            rcases hg with ⟨e, _, rfl⟩; simp [mkGate] at heq)
        simpa [I, Matrix.one_apply] using h
      · simp only [Matrix.fromBlocks_apply₂₁, matR, Matrix.of_apply]
        by_cases hex : ∃ b' : Fin p, (i, b') ∈ colorEdges r
        · rcases hex with ⟨b', hb'⟩
          have hg_mem : mkGate (i, b') ∈ (layer r).gates :=
            List.mem_map.mpr ⟨(i, b'), Finset.mem_toList.mpr hb', rfl⟩
          have h := CNOTLayer.toMatrix_mul_apply_of_mem (layer r) I hg_mem (Sum.inl b)
          have hiff : (i, b) ∈ colorEdges r ↔ b' = b := by
            constructor
            · intro hib
              by_contra hne
              rcases (Finset.mem_filter.mp hb').2 with ⟨h1, hc1⟩
              rcases (Finset.mem_filter.mp hib).2 with ⟨h2, hc2⟩
              have hedge_ne :
                  (⟨s(Sum.inl b', Sum.inr i), h1⟩ : (bipartiteMatrixGraph B).edgeSet) ≠
                  ⟨s(Sum.inl b, Sum.inr i), h2⟩ := by
                intro heq
                have hs := congrArg Subtype.val heq
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨hbe, _⟩ | ⟨hbad, _⟩
                · exact hne (Sum.inl_injective hbe)
                · cases hbad
              exact SimpleGraph.EdgeColoring.ne_of_mem col hedge_ne
                (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _) (hc1.trans hc2.symm)
            · rintro rfl; exact hb'
          simpa [mkGate, I, Matrix.one_apply, hiff] using h
        · have hnot : (i, b) ∉ colorEdges r := fun h ↦ hex ⟨b, h⟩
          have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt (layer r) I (Sum.inr i) (Sum.inl b)
            (fun g hg heq ↦ by
              simp only [layer, List.mem_map] at hg
              rcases hg with ⟨e, he, rfl⟩
              exact hex ⟨e.2, Sum.inr_injective heq ▸ Finset.mem_toList.mp he⟩)
          simpa [I, Matrix.one_apply, hnot] using h
      · simp only [Matrix.fromBlocks_apply₂₂]
        by_cases hex : ∃ b' : Fin p, (i, b') ∈ colorEdges r
        · rcases hex with ⟨b', hb'⟩
          have hg_mem : mkGate (i, b') ∈ (layer r).gates :=
            List.mem_map.mpr ⟨(i, b'), Finset.mem_toList.mpr hb', rfl⟩
          have h := CNOTLayer.toMatrix_mul_apply_of_mem (layer r) I hg_mem (Sum.inr j)
          simpa [mkGate, I, Matrix.one_apply] using h
        · have h := CNOTLayer.toMatrix_mul_apply_of_not_tgt (layer r) I (Sum.inr i) (Sum.inr j)
            (fun g hg heq ↦ by
              simp only [layer, List.mem_map] at hg
              rcases hg with ⟨e, he, rfl⟩
              exact hex ⟨e.2, Sum.inr_injective heq ▸ Finset.mem_toList.mp he⟩)
          simpa [I, Matrix.one_apply] using h
    simpa [I, mul_one] using hmul
  let C : CNOTCircuit (⊤ : SimpleGraph (Fin p ⊕ Fin p)) := foldLayers ((List.finRange k).map layer)
  have hprod : ∀ l : List (Fin k),
      (foldLayers (l.map layer)).toMatrix =
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) (ZMod 2)) 0 ((l.map matR).sum) 1 := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, foldLayers, CNOTCircuit.toMatrix_empty, List.sum_nil]
      ext (a | a) (b | b) <;> simp [Matrix.one_apply]
    | cons r rs ih =>
      simp only [List.map_cons, foldLayers, CNOTCircuit.toMatrix_append,
        CNOTCircuit.toMatrix_singleLayer, ih, hlayer_mat, fromBlocks_lower_mul, List.sum_cons]
      rw [add_comm]
  have hsum_eq : ((List.finRange k).map matR).sum = B := by
    have hlist : ((List.finRange k).map matR).sum = ∑ r : Fin k, matR r := by
      rw [← Fin.sum_univ_def]
    rw [hlist]
    ext i j
    rw [Matrix.sum_apply]
    rcases zmod2_eq_zero_or_one (B i j) with h0 | h1
    · rw [h0]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [matR, Matrix.of_apply, colorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : ¬∃ h : B i j = 1, col ⟨s(Sum.inl j, Sum.inr i), h⟩ = r := by
        rintro ⟨h1', _⟩; rw [h0] at h1'; exact zero_ne_one h1'
      simp [hnot]
    · rw [h1]
      let r₀ : Fin k := col ⟨s(Sum.inl j, Sum.inr i), h1⟩
      rw [Finset.sum_eq_single r₀]
      · simp only [matR, Matrix.of_apply, colorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        have hex : ∃ h : B i j = 1, col ⟨s(Sum.inl j, Sum.inr i), h⟩ = r₀ := ⟨h1, rfl⟩
        simp [hex]
      · intro r _ hne
        simp only [matR, Matrix.of_apply, colorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬∃ h : B i j = 1, col ⟨s(Sum.inl j, Sum.inr i), h⟩ = r := by
          rintro ⟨_, heq⟩; exact hne heq.symm
        simp [hnot]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  refine ⟨C, ?_, ?_⟩
  · simp [C, depth_foldLayers]
  · rw [hprod, hsum_eq]

/-! ## Maslov–Yang Balanced Decomposition (`main.tex:1111-1114`) -/

theorem exists_balanced_rank2_decomp {p : ℕ}
    (B : Matrix (Fin p) (Fin p) (ZMod 2)) :
    ∃ (B' : Matrix (Fin p) (Fin p) (ZMod 2)) (v₁ v₂ : Fin p → ZMod 2),
      (∀ i j, B i j + B' i j = v₁ j + v₂ i) ∧
      (∀ i : Fin p, (Finset.univ.filter fun j : Fin p ↦ B' i j = 1).card ≤ p / 2) ∧
      (∀ j : Fin p, (Finset.univ.filter fun i : Fin p ↦ B' i j = 1).card ≤ p / 2) := by
  classical
  let wt : (Fin p → ZMod 2) × (Fin p → ZMod 2) → ℕ := fun v ↦
    ((Finset.univ : Finset (Fin p × Fin p)).filter
      fun x ↦ B x.1 x.2 + v.1 x.2 + v.2 x.1 = 1).card
  obtain ⟨⟨v₁, v₂⟩, _, hmin⟩ := Finset.exists_min_image Finset.univ wt Finset.univ_nonempty
  let B' : Matrix (Fin p) (Fin p) (ZMod 2) := Matrix.of fun i j ↦ B i j + v₁ j + v₂ i
  refine ⟨B', v₁, v₂, ?_, ?_, ?_⟩
  · intro i j
    simp only [B', Matrix.of_apply]
    have h : B i j + (B i j + v₁ j + v₂ i) = (B i j + B i j) + (v₁ j + v₂ i) := by ring
    rw [h, zmod2_add_self, zero_add]
  · intro i₀
    let v₂' : Fin p → ZMod 2 := Function.update v₂ i₀ (v₂ i₀ + 1)
    have hle : wt (v₁, v₂) ≤ wt (v₁, v₂') := hmin (v₁, v₂') (Finset.mem_univ _)
    have hwt_sum : ∀ u : Fin p → ZMod 2,
        wt (v₁, u) =
          ∑ i : Fin p, (Finset.univ.filter fun j : Fin p ↦ B i j + v₁ j + u i = 1).card := by
      intro u
      simp only [wt]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_filter]
    rw [hwt_sum v₂, hwt_sum v₂'] at hle
    have hle_i₀ :
        (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂ i₀ = 1).card ≤
        (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂' i₀ = 1).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hle
      have hrest :
          ∑ x ∈ Finset.univ.erase i₀,
            (Finset.univ.filter fun j : Fin p ↦ B x j + v₁ j + v₂' x = 1).card =
          ∑ x ∈ Finset.univ.erase i₀,
            (Finset.univ.filter fun j : Fin p ↦ B x j + v₁ j + v₂ x = 1).card :=
        Finset.sum_congr rfl fun x hx ↦ by
          congr 1; ext j; simp [v₂', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      omega
    have hcomp :
        (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂' i₀ = 1).card +
        (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂ i₀ = 1).card = p := by
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂' i₀ = 1)
          (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂ i₀ = 1) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_filter] at h1 h2
        have hv : v₂' i₀ = v₂ i₀ + 1 := Function.update_self i₀ _ v₂
        rw [hv, ← add_assoc, zmod2_add_one_eq_one_iff] at h1
        rw [h1.2] at h2
        exact zero_ne_one h2.2
      have hunion :
          (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂' i₀ = 1) ∪
          (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂ i₀ = 1) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hv : v₂' i₀ = v₂ i₀ + 1 := Function.update_self i₀ _ v₂
        rw [hv, ← add_assoc, zmod2_add_one_eq_one_iff]
        exact zmod2_eq_zero_or_one _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    change (Finset.univ.filter fun j : Fin p ↦ B i₀ j + v₁ j + v₂ i₀ = 1).card ≤ p / 2
    omega
  · intro j₀
    let v₁' : Fin p → ZMod 2 := Function.update v₁ j₀ (v₁ j₀ + 1)
    have hle : wt (v₁, v₂) ≤ wt (v₁', v₂) := hmin (v₁', v₂) (Finset.mem_univ _)
    have hwt_sum : ∀ u : Fin p → ZMod 2,
        wt (u, v₂) =
          ∑ j : Fin p, (Finset.univ.filter fun i : Fin p ↦ B i j + u j + v₂ i = 1).card := by
      intro u
      simp only [wt]
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_filter]
    rw [hwt_sum v₁, hwt_sum v₁'] at hle
    have hle_j₀ :
        (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁ j₀ + v₂ i = 1).card ≤
        (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁' j₀ + v₂ i = 1).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hle
      have hrest :
          ∑ x ∈ Finset.univ.erase j₀,
            (Finset.univ.filter fun i : Fin p ↦ B i x + v₁' x + v₂ i = 1).card =
          ∑ x ∈ Finset.univ.erase j₀,
            (Finset.univ.filter fun i : Fin p ↦ B i x + v₁ x + v₂ i = 1).card :=
        Finset.sum_congr rfl fun x hx ↦ by
          congr 1; ext i; simp [v₁', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      omega
    have hcomp :
        (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁' j₀ + v₂ i = 1).card +
        (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁ j₀ + v₂ i = 1).card = p := by
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁' j₀ + v₂ i = 1)
          (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁ j₀ + v₂ i = 1) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        rw [Finset.mem_filter] at h1 h2
        have hv : v₁' j₀ = v₁ j₀ + 1 := Function.update_self j₀ _ v₁
        have hrew : B i j₀ + (v₁ j₀ + 1) + v₂ i = (B i j₀ + v₁ j₀ + v₂ i) + 1 := by ring
        rw [hv, hrew, zmod2_add_one_eq_one_iff] at h1
        rw [h1.2] at h2
        exact zero_ne_one h2.2
      have hunion :
          (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁' j₀ + v₂ i = 1) ∪
          (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁ j₀ + v₂ i = 1) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hv : v₁' j₀ = v₁ j₀ + 1 := Function.update_self j₀ _ v₁
        have hrew : B i j₀ + (v₁ j₀ + 1) + v₂ i = (B i j₀ + v₁ j₀ + v₂ i) + 1 := by ring
        rw [hv, hrew, zmod2_add_one_eq_one_iff]
        exact zmod2_eq_zero_or_one _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    change (Finset.univ.filter fun i : Fin p ↦ B i j₀ + v₁ j₀ + v₂ i = 1).card ≤ p / 2
    omega

end Papers.arxiv_2303_07302

end
