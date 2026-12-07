module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v2), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.ForbiddenFamilies

import Mathlib.Data.Set.Card

/-!
# Large-Degree and Large-Adhesion Vertex Count Characterizations

Formalizes the multipartite biclique/independent Ramsey lemma
(`multipartite_biclique_or_empty_ramsey`), the characterization of forbidden families with
uniformly bounded count of high-degree vertices (`bounded_large_degree_iff`), its $h$-index and
single-constant formulations (`bounded_degree_vertexHIndex_iff`,
`bounded_large_degree_single_const_iff`), and the characterization of forbidden families with
uniformly bounded count of high-adhesion vertices (`bounded_large_vertexAdhesion_iff`,
`bounded_vertexAdhesion_vertexHIndex_iff`).

## Main declarations

- **Multipartite Ramsey lemma**:
  `multipartite_biclique_or_empty_ramsey`.
- **Large-degree characterization and $h$-index**:
  `bounded_large_degree_iff`, `bounded_degree_vertexHIndex_iff`,
  `bounded_large_degree_single_const_iff`.
- **Large-adhesion characterization, $h$-index, and separation**:
  `bounded_large_vertexAdhesion_iff`, `bounded_vertexAdhesion_vertexHIndex_iff`,
  `largeAdhesionForbiddenFamily_two_free_top_separation`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v2`):
- `main.tex:418-420`: multipartite Ramsey lemma
  (`multipartite_biclique_or_empty_ramsey`).
- `main.tex:228-233, 422-443, 531`: large-degree count characterization,
  degree $h$-index characterization, and single-constant formulation
  (`bounded_large_degree_iff`, `bounded_degree_vertexHIndex_iff`,
  `bounded_large_degree_single_const_iff`).
- `main.tex:248-252, 471-483`: large-adhesion count and $h$-index
  characterizations (`bounded_large_vertexAdhesion_iff`,
  `bounded_vertexAdhesion_vertexHIndex_iff`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Multipartite Biclique/Empty Ramsey Lemma -/

private noncomputable def bicliqueInduceIso {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (q : ℕ) (hA : A.card = q) (hB : B.card = q) (hdisj : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    completeBipartiteGraph (Fin q) (Fin q) ≃g G.induce ((A ∪ B : Finset V) : Set V) := by
  have hA' : Fintype.card A = q := (Fintype.card_coe A).trans hA
  have hB' : Fintype.card B = q := (Fintype.card_coe B).trans hB
  let eA : Fin q ≃ A := (Fintype.equivFinOfCardEq hA').symm
  let eB : Fin q ≃ B := (Fintype.equivFinOfCardEq hB').symm
  let φ : Fin q ⊕ Fin q ≃ ↑((A ∪ B : Finset V) : Set V) :=
    { toFun := Sum.elim
        (fun i ↦ ⟨(eA i).1, Finset.mem_coe.mpr (Finset.mem_union_left B (eA i).2)⟩)
        (fun j ↦ ⟨(eB j).1, Finset.mem_coe.mpr (Finset.mem_union_right A (eB j).2)⟩)
      invFun := fun z ↦
        if hzA : z.1 ∈ A then Sum.inl (eA.symm ⟨z.1, hzA⟩)
        else Sum.inr (eB.symm ⟨z.1,
          (Finset.mem_union.mp (Finset.mem_coe.mp z.2)).resolve_left hzA⟩)
      left_inv := fun s ↦ by
        rcases s with i | j
        · simp [(eA i).2]
        · have hnotA : (eB j).1 ∉ A := Finset.disjoint_right.mp hdisj (eB j).2
          simp [hnotA]
      right_inv := fun ⟨z, hz⟩ ↦ by
        by_cases hzA : z ∈ A <;> simp [hzA] }
  refine { toEquiv := φ, map_rel_iff' := ?_ }
  intro x y
  rcases x with i | i <;> rcases y with j | j
  · change G.Adj (eA i).1 (eA j).1 ↔
      (completeBipartiteGraph (Fin q) (Fin q)).Adj (Sum.inl i) (Sum.inl j)
    simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
      and_false, false_and, or_self, iff_false]
    exact fun hG ↦ hA_ind (eA i).2 (eA j).2 (G.ne_of_adj hG) hG
  · change G.Adj (eA i).1 (eB j).1 ↔
      (completeBipartiteGraph (Fin q) (Fin q)).Adj (Sum.inl i) (Sum.inr j)
    simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or,
      iff_true]
    exact hadj (eA i).1 (eA i).2 (eB j).1 (eB j).2
  · change G.Adj (eB i).1 (eA j).1 ↔
      (completeBipartiteGraph (Fin q) (Fin q)).Adj (Sum.inr i) (Sum.inl j)
    simp only [completeBipartiteGraph_adj, Sum.isRight_inr, Sum.isLeft_inl, and_self, or_true,
      iff_true]
    exact (hadj (eA j).1 (eA j).2 (eB i).1 (eB i).2).symm
  · change G.Adj (eB i).1 (eB j).1 ↔
      (completeBipartiteGraph (Fin q) (Fin q)).Adj (Sum.inr i) (Sum.inr j)
    simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
      and_false, false_and, or_self, iff_false]
    exact fun hG ↦ hB_ind (eB i).2 (eB j).2 (G.ne_of_adj hG) hG

private noncomputable def emptyUnionInduceIso {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (q : ℕ) (hA : A.card = q) (hB : B.card = q) (hdisj : Disjoint A B)
    (hA_ind : G.IsIndepSet (A : Set V)) (hB_ind : G.IsIndepSet (B : Set V))
    (hnadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    (⊥ : SimpleGraph (Fin (2 * q))) ≃g G.induce ((A ∪ B : Finset V) : Set V) := by
  have hcard : Fintype.card ↑((A ∪ B : Finset V) : Set V) = 2 * q := by
    change Fintype.card ↥(A ∪ B) = 2 * q
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj, hA, hB]
    omega
  refine { toEquiv := (Fintype.equivFinOfCardEq hcard).symm, map_rel_iff' := ?_ }
  intro x y
  simp only [induce_adj, bot_adj, iff_false]
  let u := (Fintype.equivFinOfCardEq hcard).symm x
  let v := (Fintype.equivFinOfCardEq hcard).symm y
  change ¬ G.Adj u.1 v.1
  intro hG
  have hne : u.1 ≠ v.1 := G.ne_of_adj hG
  rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with huA | huB <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp v.2) with hvA | hvB
  · exact hA_ind huA hvA hne hG
  · exact hnadj u.1 huA v.1 hvB hG
  · exact hnadj v.1 hvA u.1 huB hG.symm
  · exact hB_ind huB hvB hne hG

/-- Multipartite biclique/independent Ramsey lemma: for any positive integers `k, q ≥ 1`, there
exists a positive integer `M` (`multipartiteBicliqueRamsey k q`) such that in any `k`-partite
configuration of pairwise disjoint independent sets `P i` of size `≥ M` in `G`, there exist
`q`-element subsets `U i ⊆ P i` every pair of which induces either a biclique $K_{q,q}$ or an
edgeless graph $E_{2q}$. -/
theorem multipartite_biclique_or_empty_ramsey.{u} {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ {V : Type u} (G : SimpleGraph V) (P : Fin k → Finset V),
        (Pairwise fun i j ↦ Disjoint (P i) (P j)) →
        (∀ i, G.IsIndepSet (P i : Set V)) →
        (∀ i, M ≤ (P i).card) →
        ∃ U : Fin k → Finset V,
          (∀ i, U i ⊆ P i ∧ (U i).card = q) ∧
          ∀ ⦃i j : Fin k⦄, i ≠ j →
            ((∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v) ∧
              Nonempty (completeBipartiteGraph (Fin q) (Fin q) ≃g
                G.induce ((U i : Set V) ∪ (U j : Set V)))) ∨
            ((∀ u ∈ U i, ∀ v ∈ U j, ¬ G.Adj u v) ∧
              Nonempty ((⊥ : SimpleGraph (Fin (2 * q))) ≃g
                G.induce ((U i : Set V) ∪ (U j : Set V)))) := by
  let M := multipartiteBicliqueRamsey k q
  have hM_pos : 1 ≤ M := hq.trans (le_multipartiteBicliqueRamsey_of_one_le hk)
  have hMR : IsMultipartiteBicliqueRamsey M k q := (isLeast_multipartiteBicliqueRamsey k q).1
  refine ⟨M, hM_pos, fun {V} G P hdisj hind hcard ↦ ?_⟩
  classical
  obtain ⟨U, hU_sub, hU_disj, hU_adj⟩ := hMR.exists_subset_disjoint G hdisj hcard
  refine ⟨U, hU_sub, fun i j hij ↦ ?_⟩
  have hUi_ind : G.IsIndepSet (U i : Set V) :=
    (hind i).mono (Finset.coe_subset.mpr (hU_sub i).1)
  have hUj_ind : G.IsIndepSet (U j : Set V) :=
    (hind j).mono (Finset.coe_subset.mpr (hU_sub j).1)
  have hunion : ((U i ∪ U j : Finset V) : Set V) = (U i : Set V) ∪ (U j : Set V) :=
    Finset.coe_union (U i) (U j)
  rcases hU_adj hij with hadj | hnadj
  · refine Or.inl ⟨hadj, ?_⟩
    rw [← hunion]
    exact ⟨bicliqueInduceIso G (U i) (U j) q (hU_sub i).2 (hU_sub j).2
      (hU_disj hij) hUi_ind hUj_ind hadj⟩
  · refine Or.inr ⟨hnadj, ?_⟩
    rw [← hunion]
    exact ⟨emptyUnionInduceIso G (U i) (U j) q (hU_sub i).2 (hU_sub j).2
      (hU_disj hij) hUi_ind hUj_ind hnadj⟩

/-! ### 2. Bounded Count of High-Degree Vertices and Degree $h$-Index -/

private lemma exists_emb_of_le_ncard {V : Type*} [Finite V] {P : V → Prop} {k : ℕ}
    (hk : k ≤ {v : V | P v}.ncard) :
    ∃ v : Fin k ↪ V, ∀ i : Fin k, P (v i) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter P
  have hScard : k ≤ S.card := by
    have heq : (S : Set V) = {v : V | P v} := by ext x; simp [S]
    rwa [← Set.ncard_coe_finset, heq]
  have hcardS : Fintype.card S = S.card := Fintype.card_coe S
  let e : Fin k ↪ S :=
    (Fin.castLEEmb (hScard.trans_eq hcardS.symm)).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype _),
    fun i ↦ (Finset.mem_filter.mp (e i).2).2⟩

private lemma exists_disjoint_blocks_in_finsets {V : Type*}
    {m N₃ : ℕ} (v : Fin m ↪ V) (S : Fin m → Finset V)
    (hcard : ∀ i : Fin m, m * N₃ + m ≤ (S i).card) :
    ∀ k : ℕ, (hk : k ≤ m) →
      ∃ w : Fin k → Fin N₃ ↪ V,
        (∀ a : Fin k, ∀ j : Fin N₃, w a j ∈ S ⟨a.1, a.2.trans_le hk⟩) ∧
        (∀ i : Fin m, ∀ a : Fin k, ∀ j : Fin N₃, w a j ≠ v i) ∧
        (∀ a₁ a₂ : Fin k, ∀ j₁ j₂ : Fin N₃, w a₁ j₁ = w a₂ j₂ → a₁ = a₂ ∧ j₁ = j₂) := by
  intro k
  classical
  induction k with
  | zero =>
    intro _
    exact ⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun _ a ↦ a.elim0, fun a₁ ↦ a₁.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨w₀, hw₀_mem, hw₀_ne_v, hw₀_inj⟩ := ih (Nat.le_of_succ_le hk)
    let ik : Fin m := ⟨k, hk⟩
    let Uv : Finset V := Finset.univ.image v
    let Uw : Finset V := (Finset.univ : Finset (Fin k × Fin N₃)).image (fun p ↦ w₀ p.1 p.2)
    let U : Finset V := Uv ∪ Uw
    have hU_le : U.card ≤ m + k * N₃ := by
      calc
        U.card ≤ Uv.card + Uw.card := Finset.card_union_le Uv Uw
        _ ≤ (Finset.univ : Finset (Fin m)).card +
            (Finset.univ : Finset (Fin k × Fin N₃)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = m + k * N₃ := by simp
    let R : Finset V := S ik \ U
    have hR_card : N₃ ≤ R.card := by
      have hsdiff : (S ik).card - U.card ≤ R.card := Finset.le_card_sdiff U (S ik)
      have hSik : m * N₃ + m ≤ (S ik).card := hcard ik
      have hk_mul : k * N₃ + N₃ ≤ m * N₃ := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right N₃ hk
      omega
    have hR_coe : Fintype.card R = R.card := Fintype.card_coe R
    let eR : Fin N₃ ↪ V :=
      ((Fin.castLEEmb (hR_card.trans_eq hR_coe.symm)).trans
        (Fintype.equivFin R).symm.toEmbedding).trans (Function.Embedding.subtype _)
    have heR_mem : ∀ j : Fin N₃, eR j ∈ R := fun j ↦
      ((Fintype.equivFin R).symm (Fin.castLEEmb (hR_card.trans_eq hR_coe.symm) j)).2
    let w : Fin (k + 1) → Fin N₃ ↪ V := fun a ↦
      if ha : a.1 < k then w₀ ⟨a.1, ha⟩ else eR
    refine ⟨w, ?_, ?_, ?_⟩
    · intro a j
      dsimp only [w]
      split_ifs with ha
      · exact hw₀_mem ⟨a.1, ha⟩ j
      · have hak : a.1 = k := by omega
        have hik_eq : (⟨a.1, a.2.trans_le hk⟩ : Fin m) = ik := Fin.ext hak
        rw [hik_eq]
        exact (Finset.mem_sdiff.mp (heR_mem j)).1
    · intro i a j
      dsimp only [w]
      split_ifs with ha
      · exact hw₀_ne_v i ⟨a.1, ha⟩ j
      · intro heq
        have hmemU : eR j ∈ U :=
          heq.symm ▸ Finset.mem_union_left Uw (Finset.mem_image_of_mem v (Finset.mem_univ i))
        exact (Finset.mem_sdiff.mp (heR_mem j)).2 hmemU
    · intro a₁ a₂ j₁ j₂ heq
      dsimp only [w] at heq
      split_ifs at heq with ha₁ ha₂ ha₂
      · obtain ⟨ha, hj⟩ := hw₀_inj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ j₁ j₂ heq
        exact ⟨Fin.ext (congrArg (Fin.val : Fin k → ℕ) ha), hj⟩
      · exfalso
        have hmemUw : w₀ ⟨a₁.1, ha₁⟩ j₁ ∈ Uw :=
          Finset.mem_image.mpr ⟨(⟨a₁.1, ha₁⟩, j₁), Finset.mem_univ _, rfl⟩
        have hmemU : eR j₂ ∈ U := heq ▸ Finset.mem_union_right Uv hmemUw
        exact (Finset.mem_sdiff.mp (heR_mem j₂)).2 hmemU
      · exfalso
        have hmemUw : w₀ ⟨a₂.1, ha₂⟩ j₂ ∈ Uw :=
          Finset.mem_image.mpr ⟨(⟨a₂.1, ha₂⟩, j₂), Finset.mem_univ _, rfl⟩
        have hmemU : eR j₁ ∈ U := heq.symm ▸ Finset.mem_union_right Uv hmemUw
        exact (Finset.mem_sdiff.mp (heR_mem j₁)).2 hmemU
      · exact ⟨Fin.ext (by omega), eR.injective heq⟩

private lemma degree_completeBipartiteGraph_inl (m n : ℕ) (i : Fin m)
    [Fintype ((completeBipartiteGraph (Fin m) (Fin n)).neighborSet (Sum.inl i))] :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (Sum.inl i) = n := by
  classical
  let B := completeBipartiteGraph (Fin m) (Fin n)
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (Equiv.ofBijective
    (fun j : Fin n ↦ (⟨Sum.inr j, by simp [B]⟩ : B.neighborSet (Sum.inl i)))
    ⟨fun j₁ j₂ h ↦ Sum.inr.inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      rcases x with a | b
      · simp [B] at hx
      · exact ⟨b, rfl⟩⟩).symm, Fintype.card_fin]

private lemma degree_disjointStars_center (n : ℕ) (i : Fin n)
    [Fintype (((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).neighborSet
      (i, Sum.inl 0))] :
    ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).degree
      (i, Sum.inl 0) = n := by
  let G := (⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)
  rw [← card_neighborSet_eq_degree, Fintype.card_congr (Equiv.ofBijective
    (fun j : Fin n ↦ (⟨(i, Sum.inr j), by simp [G, boxProd_adj]⟩ :
      G.neighborSet (i, Sum.inl 0)))
    ⟨fun j₁ j₂ h ↦ Sum.inr.inj (Prod.mk.inj (congrArg Subtype.val h)).2,
     fun ⟨⟨i', s⟩, hx⟩ ↦ by
      change G.Adj (i, Sum.inl 0) (i', s) at hx
      rcases s with a | b
      · simp [G, boxProd_adj] at hx
      · simp only [G, boxProd_adj, bot_adj, false_and, false_or, completeBipartiteGraph_adj,
          Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, true_and] at hx
        exact ⟨b, Subtype.ext (Prod.ext hx rfl)⟩⟩).symm, Fintype.card_fin]

private lemma le_ncard_of_embedding {V : Type*} [Finite V] {P : V → Prop} {n : ℕ}
    (f : Fin n ↪ V) (hf : ∀ i : Fin n, P (f i)) :
    n ≤ {v : V | P v}.ncard := by
  have hsub : Set.range f ⊆ {v : V | P v} := by
    rintro _ ⟨i, rfl⟩
    exact hf i
  calc
    n = Nat.card (Fin n) := (Nat.card_fin n).symm
    _ = (Set.univ : Set (Fin n)).ncard := (Set.ncard_univ (Fin n)).symm
    _ = (Set.range f).ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ f.injective]
    _ ≤ {v : V | P v}.ncard := Set.ncard_le_ncard hsub

private lemma embed_complete_of_adj {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : Fin n ↪ V) (hadj : ∀ ⦃a b : Fin n⦄, a < b → G.Adj (f a) (f b)) :
    (⊤ : SimpleGraph (Fin n)) ⊴ G := by
  refine ⟨{
    toEmbedding := f
    map_rel_iff' := fun {a b} ↦ by
      simp only [top_adj]
      refine ⟨fun h heq ↦ G.ne_of_adj h (congrArg f heq), fun hne ↦ ?_⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hadj hlt
      · exact absurd rfl hne
      · exact (hadj hgt).symm }⟩

private lemma embed_biclique_of_indep_adj {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (fL fR : Fin n ↪ V)
    (hL_ind : ∀ ⦃a b : Fin n⦄, a ≠ b → ¬ G.Adj (fL a) (fL b))
    (hR_ind : ∀ ⦃a b : Fin n⦄, a ≠ b → ¬ G.Adj (fR a) (fR b))
    (hadj : ∀ a b : Fin n, G.Adj (fL a) (fR b)) :
    completeBipartiteGraph (Fin n) (Fin n) ⊴ G := by
  have hdisj : ∀ a b : Fin n, fL a ≠ fR b :=
    fun a b heq ↦ G.ne_of_adj (hadj a b) heq
  let φ : Fin n ⊕ Fin n ↪ V :=
    ⟨Sum.elim fL fR, fun x y h ↦ by
      rcases x with a | a <;> rcases y with b | b
      · exact congrArg Sum.inl (fL.injective h)
      · exact absurd h (hdisj a b)
      · exact absurd h.symm (hdisj b a)
      · exact congrArg Sum.inr (fR.injective h)⟩
  refine ⟨{
    toEmbedding := φ
    map_rel_iff' := fun {x y} ↦ by
      rcases x with a | a <;> rcases y with b | b
      · change G.Adj (fL a) (fL b) ↔
          (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl a) (Sum.inl b)
        simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
          Bool.false_eq_true, and_false, false_and, or_self, iff_false]
        exact fun hG ↦ hL_ind (fun hab ↦ G.ne_of_adj hG (congrArg fL hab)) hG
      · change G.Adj (fL a) (fR b) ↔
          (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl a) (Sum.inr b)
        simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr, and_self,
          true_or, iff_true]
        exact hadj a b
      · change G.Adj (fR a) (fL b) ↔
          (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inr a) (Sum.inl b)
        simp only [completeBipartiteGraph_adj, Sum.isRight_inr, Sum.isLeft_inl, and_self,
          or_true, iff_true]
        exact (hadj b a).symm
      · change G.Adj (fR a) (fR b) ↔
          (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inr a) (Sum.inr b)
        simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
          Bool.false_eq_true, and_false, false_and, or_self, iff_false]
        exact fun hG ↦ hR_ind (fun hab ↦ G.ne_of_adj hG (congrArg fR hab)) hG }⟩

private lemma embed_disjoint_stars {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (c : Fin n ↪ V) (leaf : Fin n → Fin n ↪ V)
    (hc_leaf_ne : ∀ i₁ i₂ j, c i₁ ≠ leaf i₂ j)
    (hleaf_inj : ∀ i₁ i₂ j₁ j₂, leaf i₁ j₁ = leaf i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hc_ind : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → ¬ G.Adj (c i₁) (c i₂))
    (hc_adj : ∀ i j : Fin n, G.Adj (c i) (leaf i j))
    (hc_nadj : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → ∀ j : Fin n, ¬ G.Adj (c i₁) (leaf i₂ j))
    (hleaf_ind : ∀ i₁ i₂ j₁ j₂, ¬ G.Adj (leaf i₁ j₁) (leaf i₂ j₂)) :
    ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) ⊴ G := by
  let φ : Fin n × (Fin 1 ⊕ Fin n) → V := fun p ↦
    match p.2 with
    | .inl _ => c p.1
    | .inr j => leaf p.1 j
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, a₁ | j₁⟩ ⟨i₂, a₂ | j₂⟩ h
    · exact Prod.ext (c.injective h) (congrArg Sum.inl (Subsingleton.elim a₁ a₂))
    · exact absurd h (hc_leaf_ne i₁ i₂ j₂)
    · exact absurd h.symm (hc_leaf_ne i₂ i₁ j₁)
    · obtain ⟨hi, hj⟩ := hleaf_inj i₁ i₂ j₁ j₂ h
      exact Prod.ext hi (congrArg Sum.inr hj)
  refine ⟨{
    toFun := φ
    inj' := hφ_inj
    map_rel_iff' := fun {p₁ p₂} ↦ by
      rcases p₁ with ⟨i₁, a₁ | j₁⟩ <;> rcases p₂ with ⟨i₂, a₂ | j₂⟩
      · change G.Adj (c i₁) (c i₂) ↔
          ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).Adj
            (i₁, Sum.inl a₁) (i₂, Sum.inl a₂)
        simp only [boxProd_adj, bot_adj, false_and, completeBipartiteGraph_adj,
          Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, and_false, or_self, iff_false]
        exact fun hG ↦ hc_ind (fun hi ↦ G.ne_of_adj hG (congrArg c hi)) hG
      · change G.Adj (c i₁) (leaf i₂ j₂) ↔
          ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).Adj
            (i₁, Sum.inl a₁) (i₂, Sum.inr j₂)
        simp only [boxProd_adj, bot_adj, false_and, false_or, completeBipartiteGraph_adj,
          Sum.isLeft_inl, Sum.isRight_inr, and_self, true_or, true_and]
        by_cases hi : i₁ = i₂
        · subst hi; exact ⟨fun _ ↦ rfl, fun _ ↦ hc_adj i₁ j₂⟩
        · exact ⟨fun hG ↦ absurd hG (hc_nadj hi j₂), fun h ↦ absurd h hi⟩
      · change G.Adj (leaf i₁ j₁) (c i₂) ↔
          ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).Adj
            (i₁, Sum.inr j₁) (i₂, Sum.inl a₂)
        simp only [boxProd_adj, bot_adj, false_and, false_or, completeBipartiteGraph_adj,
          Sum.isRight_inr, Sum.isLeft_inl, and_self, or_true, true_and]
        by_cases hi : i₁ = i₂
        · subst hi; exact ⟨fun _ ↦ rfl, fun _ ↦ (hc_adj i₁ j₁).symm⟩
        · exact ⟨fun hG ↦ absurd hG.symm (hc_nadj (Ne.symm hi) j₁), fun h ↦ absurd h hi⟩
      · change G.Adj (leaf i₁ j₁) (leaf i₂ j₂) ↔
          ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).Adj
            (i₁, Sum.inr j₁) (i₂, Sum.inr j₂)
        simp only [boxProd_adj, bot_adj, false_and, completeBipartiteGraph_adj,
          Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self,
          iff_false]
        exact hleaf_ind i₁ i₂ j₁ j₂ }⟩

private lemma degree_top_fin (n : ℕ) (i : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree i = n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (⊤ : SimpleGraph (Fin n)).neighborFinset i = Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- Characterization of forbidden families $\mathcal{H}$ with uniformly bounded count of
high-degree vertices: there exist constants $c_1, c_2$ such that
$\#\{v \in V(G) : \deg(v) \ge c_1\} < c_2$ for every finite $\mathcal{H}$-free graph $G$ if and
only if $\mathcal{H} \le \{K_n, K_{n,n}, nK_{1,n}\}$ for some integer $n \ge 1$. -/
theorem bounded_large_degree_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFamilyFree ℋ G → {v : V | c₁ ≤ G.degree v}.ncard < c₂) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeDegForbiddenFamily n) := by
  classical
  constructor
  · rintro ⟨c₁, c₂, hc⟩
    let n := c₁ + c₂ + 2
    refine ⟨n, by omega, ?_⟩
    rw [largeDegForbiddenFamily_def, familyLe_insert_right, familyLe_insert_right,
      familyLe_singleton_right]
    refine ⟨?_, ?_, ?_⟩
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      let K := (⊤ : SimpleGraph (Fin n))
      let G₀ := uliftGraph.{u} K
      have e₀ : G₀ ≃g K := uliftGraphIso.{u} K
      have hlt := hc G₀ ((isFamilyFree_congr e₀).mpr hfree)
      rw [ncard_setOf_le_congr e₀.symm.toEquiv (fun x ↦ e₀.symm.degree_eq x) c₁] at hlt
      have hge : n ≤ {x : Fin n | c₁ ≤ K.degree x}.ncard :=
        le_ncard_of_embedding (Function.Embedding.refl _) fun i ↦ by
          change c₁ ≤ (⊤ : SimpleGraph (Fin n)).degree i
          rw [degree_top_fin]; omega
      omega
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      let B := completeBipartiteGraph (Fin n) (Fin n)
      let G₁ := uliftGraph.{u} B
      have e₁ : G₁ ≃g B := uliftGraphIso.{u} B
      have hlt := hc G₁ ((isFamilyFree_congr e₁).mpr hfree)
      rw [ncard_setOf_le_congr e₁.symm.toEquiv (fun x ↦ e₁.symm.degree_eq x) c₁] at hlt
      have hge : n ≤ {x : Fin n ⊕ Fin n | c₁ ≤ B.degree x}.ncard :=
        le_ncard_of_embedding Function.Embedding.inl fun i ↦ by
          change c₁ ≤ B.degree (Sum.inl i)
          rw [degree_completeBipartiteGraph_inl]; omega
      omega
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      let S := (⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)
      let G₂ := uliftGraph.{u} S
      have e₂ : G₂ ≃g S := uliftGraphIso.{u} S
      have hlt := hc G₂ ((isFamilyFree_congr e₂).mpr hfree)
      rw [ncard_setOf_le_congr e₂.symm.toEquiv (fun x ↦ e₂.symm.degree_eq x) c₁] at hlt
      let emb : Fin n ↪ Fin n × (Fin 1 ⊕ Fin n) :=
        ⟨fun i ↦ (i, Sum.inl 0), fun i₁ i₂ h ↦ (Prod.mk.inj h).1⟩
      have hge : n ≤ {x : Fin n × (Fin 1 ⊕ Fin n) | c₁ ≤ S.degree x}.ncard :=
        le_ncard_of_embedding emb fun i ↦ by
          change c₁ ≤ S.degree (i, Sum.inl 0)
          have hdeg : S.degree (i, Sum.inl 0) = n := degree_disjointStars_center n i
          omega
      omega
  · rintro ⟨n, hn, hle⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨1, 1, fun {V} _ G _ hfree ↦ ?_⟩
      have hfreeL : IsFamilyFree (largeDegForbiddenFamily 1) G := hle.isFamilyFree hfree
      have hK1 : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 1)) :=
        hfreeL.free_of_mem_pack (by simp [largeDegForbiddenFamily_def])
      have hempty : {v : V | 1 ≤ G.degree v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro _
        exact hK1 ⟨{
          toFun := fun _ ↦ v
          inj' := fun a b _ ↦ Subsingleton.elim a b
          map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }⟩
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_lt_one
    · let N₃ := cliqueRamsey n n
      let κ := Bool × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin n → Bool)
      let N₂ := multicolorCliqueRamsey (fun _ : κ ↦ 2 * n)
      let N₁ := N₂ * N₃ + N₂
      refine ⟨N₁, N₂, fun {V} _ G _ hfree ↦ ?_⟩
      have hfreeL : IsFamilyFree (largeDegForbiddenFamily n) G := hle.isFamilyFree hfree
      have hKn : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin n)) :=
        hfreeL.free_of_mem_pack (by simp [largeDegForbiddenFamily_def])
      have hKnn : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin n) (Fin n)) :=
        hfreeL.free_of_mem_pack (by simp [largeDegForbiddenFamily_def])
      have hnS : G.IsInducedSubgraphFree
          ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) :=
        hfreeL.free_of_mem_pack (by simp [largeDegForbiddenFamily_def])
      by_contra hge
      push Not at hge
      obtain ⟨v, hv_deg⟩ := exists_emb_of_le_ncard hge
      have hcard_nbr : ∀ i : Fin N₂, N₂ * N₃ + N₂ ≤ (G.neighborFinset (v i)).card := fun i ↦ by
        rw [card_neighborFinset_eq_degree]
        exact hv_deg i
      obtain ⟨w, hw_mem, hw_ne_v, hw_inj⟩ :=
        exists_disjoint_blocks_in_finsets v (fun i ↦ G.neighborFinset (v i)) hcard_nbr N₂ le_rfl
      have hw_adj : ∀ i : Fin N₂, ∀ j : Fin N₃, G.Adj (v i) (w i j) := fun i j ↦
        (mem_neighborFinset G (v i) (w i j)).mp (hw_mem i j)
      have hex_ind : ∀ i : Fin N₂, ∃ g : Fin n ↪ Fin N₃,
          ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ¬ G.Adj (w i (g j₁)) (w i (g j₂)) := fun i ↦ by
        rcases exists_clique_or_indep_of_cliqueRamsey G n n (w i) with ⟨f, hf⟩ | ⟨g, hg⟩
        · exfalso
          exact hKn (embed_complete_of_adj (f.trans (w i)) fun {a b} hab ↦ hf a b (ne_of_lt hab))
        · exact ⟨g, hg⟩
      choose g hg_ind using hex_ind
      let u : Fin N₂ → Fin n ↪ V := fun i ↦ (g i).trans (w i)
      have hu_adj : ∀ i : Fin N₂, ∀ j : Fin n, G.Adj (v i) (u i j) := fun i j ↦ hw_adj i (g i j)
      have hu_ne_v : ∀ i₁ i₂ : Fin N₂, ∀ j : Fin n, u i₂ j ≠ v i₁ := fun i₁ i₂ j ↦
        hw_ne_v i₁ i₂ (g i₂ j)
      have hu_inj : ∀ i₁ i₂ : Fin N₂, ∀ j₁ j₂ : Fin n,
          u i₁ j₁ = u i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := fun i₁ i₂ j₁ j₂ h ↦ by
        obtain ⟨hi, hj⟩ := hw_inj i₁ i₂ (g i₁ j₁) (g i₂ j₂) h
        subst hi
        exact ⟨rfl, (g i₁).injective hj⟩
      have hu_ind_same : ∀ i : Fin N₂, ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ →
          ¬ G.Adj (u i j₁) (u i j₂) := fun i j₁ j₂ hj ↦ hg_ind i j₁ j₂ hj
      let col : ∀ i₁ i₂ : Fin N₂, i₁ < i₂ → κ := fun i₁ i₂ _ ↦
        (decide (G.Adj (v i₁) (v i₂)),
         fun j ↦ decide (G.Adj (v i₁) (u i₂ j)),
         fun j ↦ decide (G.Adj (v i₂) (u i₁ j)),
         fun j₁ j₂ ↦ decide (G.Adj (u i₁ j₁) (u i₂ j₂)))
      obtain ⟨⟨c_vv, c_vu, c_uv, c_uu⟩, e, hmono⟩ :=
        exists_orderEmb_monochromatic_of_multicolorCliqueRamsey (κ := κ) (2 * n) col
      have h_vv : ∀ ⦃a b : Fin (2 * n)⦄, a < b →
          decide (G.Adj (v (e a)) (v (e b))) = c_vv := fun a b hab ↦
        congrArg Prod.fst (hmono hab)
      have h_vu : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin n,
          decide (G.Adj (v (e a)) (u (e b) j)) = c_vu j := fun a b hab j ↦
        congrFun (congrArg (fun x ↦ x.2.1) (hmono hab)) j
      have h_uv : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin n,
          decide (G.Adj (v (e b)) (u (e a) j)) = c_uv j := fun a b hab j ↦
        congrFun (congrArg (fun x ↦ x.2.2.1) (hmono hab)) j
      have h_uu : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j₁ j₂ : Fin n,
          decide (G.Adj (u (e a) j₁) (u (e b) j₂)) = c_uu j₁ j₂ := fun a b hab j₁ j₂ ↦
        congrFun (congrFun (congrArg (fun x ↦ x.2.2.2) (hmono hab)) j₁) j₂
      let lo : Fin n ↪ Fin (2 * n) :=
        ⟨fun a ↦ ⟨a.1, by omega⟩, fun a b h ↦ by
          have hv : a.1 = b.1 := congrArg (Fin.val : Fin (2 * n) → ℕ) h
          exact Fin.ext hv⟩
      let hi : Fin n ↪ Fin (2 * n) :=
        ⟨fun b ↦ ⟨n + b.1, by omega⟩, fun a b h ↦ by
          have hv : n + a.1 = n + b.1 := congrArg (Fin.val : Fin (2 * n) → ℕ) h
          exact Fin.ext (by omega)⟩
      have hlo_lt : ∀ ⦃a b : Fin n⦄, a < b → lo a < lo b := fun _ _ h ↦ h
      have hlo_hi_lt : ∀ a b : Fin n, lo a < hi b := fun a b ↦ by
        change a.1 < n + b.1; omega
      have hcvv_false : c_vv = false := by
        cases hcv : c_vv with
        | false => rfl
        | true =>
          exfalso
          exact hKn (embed_complete_of_adj (lo.trans (e.toEmbedding.trans v))
            fun {a b} hab ↦ of_decide_eq_true ((h_vv (hlo_lt hab)).trans hcv))
      have hv_ind : ∀ ⦃a b : Fin (2 * n)⦄, a ≠ b → ¬ G.Adj (v (e a)) (v (e b)) := by
        intro a b hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact of_decide_eq_false ((h_vv hlt).trans hcvv_false)
        · exact fun h ↦ of_decide_eq_false ((h_vv hgt).trans hcvv_false) h.symm
      have hcuu_diag : ∀ j : Fin n, c_uu j j = false := fun j ↦ by
        cases hcj : c_uu j j with
        | false => rfl
        | true =>
          exfalso
          let f_diag : Fin n ↪ V :=
            ⟨fun a ↦ u (e (lo a)) j,
             fun a b h ↦ lo.injective (e.injective (hu_inj _ _ j j h).1)⟩
          exact hKn (embed_complete_of_adj f_diag
            fun {a b} hab ↦ of_decide_eq_true ((h_uu (hlo_lt hab) j j).trans hcj))
      have hu_col_ind : ∀ j : Fin n, ∀ ⦃a b : Fin (2 * n)⦄, a ≠ b →
          ¬ G.Adj (u (e a) j) (u (e b) j) := by
        intro j a b hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact of_decide_eq_false ((h_uu hlt j j).trans (hcuu_diag j))
        · exact fun h ↦ of_decide_eq_false ((h_uu hgt j j).trans (hcuu_diag j)) h.symm
      have hcuu_false : ∀ j₁ j₂ : Fin n, c_uu j₁ j₂ = false := fun j₁ j₂ ↦ by
        cases hc12 : c_uu j₁ j₂ with
        | false => rfl
        | true =>
          exfalso
          let fL : Fin n ↪ V :=
            ⟨fun a ↦ u (e (lo a)) j₁,
             fun a b h ↦ lo.injective (e.injective (hu_inj _ _ j₁ j₁ h).1)⟩
          let fR : Fin n ↪ V :=
            ⟨fun b ↦ u (e (hi b)) j₂,
             fun a b h ↦ hi.injective (e.injective (hu_inj _ _ j₂ j₂ h).1)⟩
          exact hKnn (embed_biclique_of_indep_adj fL fR
            (fun {a b} hab ↦ hu_col_ind j₁ (lo.injective.ne hab))
            (fun {a b} hab ↦ hu_col_ind j₂ (hi.injective.ne hab))
            (fun a b ↦ of_decide_eq_true ((h_uu (hlo_hi_lt a b) j₁ j₂).trans hc12)))
      have hcvu_false : ∀ j : Fin n, c_vu j = false := fun j ↦ by
        cases hcj : c_vu j with
        | false => rfl
        | true =>
          exfalso
          let fL : Fin n ↪ V := lo.trans (e.toEmbedding.trans v)
          let fR : Fin n ↪ V :=
            ⟨fun b ↦ u (e (hi b)) j,
             fun a b h ↦ hi.injective (e.injective (hu_inj _ _ j j h).1)⟩
          exact hKnn (embed_biclique_of_indep_adj fL fR
            (fun {a b} hab ↦ hv_ind (lo.injective.ne hab))
            (fun {a b} hab ↦ hu_col_ind j (hi.injective.ne hab))
            (fun a b ↦ of_decide_eq_true ((h_vu (hlo_hi_lt a b) j).trans hcj)))
      have hcuv_false : ∀ j : Fin n, c_uv j = false := fun j ↦ by
        cases hcj : c_uv j with
        | false => rfl
        | true =>
          exfalso
          let fL : Fin n ↪ V := hi.trans (e.toEmbedding.trans v)
          let fR : Fin n ↪ V :=
            ⟨fun a ↦ u (e (lo a)) j,
             fun a b h ↦ lo.injective (e.injective (hu_inj _ _ j j h).1)⟩
          exact hKnn (embed_biclique_of_indep_adj fL fR
            (fun {a b} hab ↦ hv_ind (hi.injective.ne hab))
            (fun {a b} hab ↦ hu_col_ind j (lo.injective.ne hab))
            (fun b a ↦ of_decide_eq_true ((h_uv (hlo_hi_lt a b) j).trans hcj)))
      let c_emb : Fin n ↪ V := lo.trans (e.toEmbedding.trans v)
      let leaf_emb : Fin n → Fin n ↪ V := fun a ↦ u (e (lo a))
      exact hnS (embed_disjoint_stars c_emb leaf_emb
        (fun a₁ a₂ j h ↦ hu_ne_v (e (lo a₁)) (e (lo a₂)) j h.symm)
        (fun a₁ a₂ j₁ j₂ h ↦ by
          obtain ⟨he, hj⟩ := hu_inj (e (lo a₁)) (e (lo a₂)) j₁ j₂ h
          exact ⟨lo.injective (e.injective he), hj⟩)
        (fun {a₁ a₂} ha ↦ hv_ind (lo.injective.ne ha))
        (fun a j ↦ hu_adj (e (lo a)) j)
        (fun {a₁ a₂} ha j ↦ by
          rcases lt_or_gt_of_ne ha with hlt | hgt
          · exact of_decide_eq_false ((h_vu (hlo_lt hlt) j).trans (hcvu_false j))
          · exact of_decide_eq_false ((h_uv (hlo_lt hgt) j).trans (hcuv_false j)))
        (fun a₁ a₂ j₁ j₂ ↦ by
          by_cases ha : a₁ = a₂
          · subst ha
            by_cases hj : j₁ = j₂
            · subst hj; exact G.loopless.irrefl _
            · exact hu_ind_same (e (lo a₁)) hj
          · rcases lt_or_gt_of_ne ha with hlt | hgt
            · exact of_decide_eq_false ((h_uu (hlo_lt hlt) j₁ j₂).trans (hcuu_false j₁ j₂))
            · exact fun h ↦ of_decide_eq_false
                ((h_uu (hlo_lt hgt) j₂ j₁).trans (hcuu_false j₂ j₁)) h.symm))

/-- Uniform boundedness of the degree $h$-index `vertexHIndex (fun v ↦ G.degree v)` across all
finite $\mathcal{H}$-free graphs `G` holds if and only if
$\mathcal{H} \le \{K_n, K_{n,n}, nK_{1,n}\}$ for some integer $n \ge 1$. -/
theorem bounded_degree_vertexHIndex_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFamilyFree ℋ G → vertexHIndex (fun v ↦ G.degree v) ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeDegForbiddenFamily n) := by
  have h12 :
      (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsFamilyFree ℋ G → vertexHIndex (fun v ↦ G.degree v) ≤ c) ↔
      (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsFamilyFree ℋ G → {v : V | c₁ ≤ G.degree v}.ncard < c₂) := by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c + 1, c + 1, fun {V} _ G _ hfree ↦ vertexHIndex_le_iff.mp (hc G hfree)⟩
    · rintro ⟨c₁, c₂, hc⟩
      refine ⟨c₁ + c₂, fun {V} _ G _ hfree ↦ vertexHIndex_le_iff.mpr ?_⟩
      have hsub : {v : V | c₁ + c₂ + 1 ≤ G.degree v} ⊆ {v : V | c₁ ≤ G.degree v} :=
        fun _ (hv : c₁ + c₂ + 1 ≤ _) ↦ show c₁ ≤ _ by omega
      exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) ((hc G hfree).trans_le (by omega))
  exact h12.trans (bounded_large_degree_iff.{u} ℋ)

/-- Single-constant threshold formulation of `bounded_large_degree_iff`: there exists a single
constant $c$ with $\#\{v \in V(G) : \deg(v) \ge c\} < c$ for every finite $\mathcal{H}$-free graph
`G` if and only if $\mathcal{H} \le \{K_n, K_{n,n}, nK_{1,n}\}$ for some integer $n \ge 1$. -/
theorem bounded_large_degree_single_const_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFamilyFree ℋ G → {v : V | c ≤ G.degree v}.ncard < c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeDegForbiddenFamily n) := by
  have h12 :
      (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsFamilyFree ℋ G → {v : V | c ≤ G.degree v}.ncard < c) ↔
      (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsFamilyFree ℋ G → {v : V | c₁ ≤ G.degree v}.ncard < c₂) := by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, c, hc⟩
    · rintro ⟨c₁, c₂, hc⟩
      refine ⟨c₁ + c₂ + 1, fun {V} _ G _ hfree ↦ ?_⟩
      have hsub : {v : V | c₁ + c₂ + 1 ≤ G.degree v} ⊆ {v : V | c₁ ≤ G.degree v} :=
        fun _ (hv : c₁ + c₂ + 1 ≤ _) ↦ show c₁ ≤ _ by omega
      exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) ((hc G hfree).trans_le (by omega))
  exact h12.trans (bounded_large_degree_iff.{u} ℋ)

/-! ### 3. Bounded Count of High-Adhesion Vertices, $h$-Index, and Separation -/

private lemma vertexAdhesion_disjointStars_center (n : ℕ) (i : Fin n) :
    ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)).vertexAdhesion
      (i, Sum.inl 0) = n := by
  let S := (⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)
  let C : S.ConnectedComponent := S.connectedComponentMk (i, Sum.inl 0)
  have hmem : ∀ s : Fin 1 ⊕ Fin n, (i, s) ∈ C.supp := by
    intro s
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    rcases s with a | j
    · rw [Subsingleton.elim a 0]
    · refine Adj.reachable ?_
      rw [boxProd_adj]
      exact Or.inr ⟨by simp, rfl⟩
  have hfst : ∀ p : Fin n × (Fin 1 ⊕ Fin n), p ∈ C.supp → p.1 = i := by
    intro p hp
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hp
    obtain ⟨q⟩ := hp
    have hwalk : ∀ {a b : Fin n × (Fin 1 ⊕ Fin n)} (_ : S.Walk a b), a.1 = b.1 := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        rw [boxProd_adj] at hxy
        rcases hxy with ⟨hbot, _⟩ | ⟨_, hfst_eq⟩
        · exact False.elim hbot
        · exact hfst_eq.trans ih
    exact hwalk q
  let isoC : S.induce C.supp ≃g starGraph (0 : Fin (n + 1)) :=
    { toFun := fun x ↦ match x.1.2 with
        | .inl _ => 0
        | .inr j => Fin.succ j
      invFun := Fin.cases ⟨(i, Sum.inl 0), hmem (Sum.inl 0)⟩
        (fun j ↦ ⟨(i, Sum.inr j), hmem (Sum.inr j)⟩)
      left_inv := fun y ↦ by
        rcases y with ⟨⟨i', a | j⟩, hy⟩
        · have hi' : i' = i := hfst (i', Sum.inl a) hy
          subst hi'
          exact Subtype.ext (Prod.ext rfl (congrArg Sum.inl (Subsingleton.elim 0 a)))
        · have hi' : i' = i := hfst (i', Sum.inr j) hy
          subst hi'
          rfl
      right_inv := fun k ↦ by refine Fin.cases ?_ (fun j ↦ ?_) k <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨i₁, s₁⟩, hx⟩
        rcases y with ⟨⟨i₂, s₂⟩, hy⟩
        have hi₁₂ : i₁ = i₂ := (hfst (i₁, s₁) hx).trans (hfst (i₂, s₂) hy).symm
        rcases s₁ with a₁ | j₁ <;> rcases s₂ with a₂ | j₂
        · change (starGraph (0 : Fin (n + 1))).Adj 0 0 ↔ S.Adj (i₁, Sum.inl a₁) (i₂, Sum.inl a₂)
          simp [S, boxProd_adj]
        · change (starGraph (0 : Fin (n + 1))).Adj 0 (Fin.succ j₂) ↔
            S.Adj (i₁, Sum.inl a₁) (i₂, Sum.inr j₂)
          simp [S, boxProd_adj, starGraph_adj, (Fin.succ_ne_zero j₂).symm, hi₁₂]
        · change (starGraph (0 : Fin (n + 1))).Adj (Fin.succ j₁) 0 ↔
            S.Adj (i₁, Sum.inr j₁) (i₂, Sum.inl a₂)
          simp [S, boxProd_adj, starGraph_adj, Fin.succ_ne_zero j₁, hi₁₂]
        · change (starGraph (0 : Fin (n + 1))).Adj (Fin.succ j₁) (Fin.succ j₂) ↔
            S.Adj (i₁, Sum.inr j₁) (i₂, Sum.inr j₂)
          simp [S, boxProd_adj, starGraph_adj, Fin.succ_ne_zero] }
  have hadh :=
    vertexAdhesion_induce_connectedComponent_supp S C ⟨(i, Sum.inl 0), hmem (Sum.inl 0)⟩
  have hiso := isoC.vertexAdhesion_eq ⟨(i, Sum.inl 0), hmem (Sum.inl 0)⟩
  have h0 : isoC ⟨(i, Sum.inl 0), hmem (Sum.inl 0)⟩ = 0 := rfl
  rw [h0, starGraph_vertexAdhesion_center n] at hiso
  exact hadh.symm.trans hiso.symm

private lemma le_vertexAdhesion_attachPendants_top (n : ℕ) (i : Fin n) :
    n ≤ ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).vertexAdhesion (Sum.inl i) := by
  let K := ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))
  let v₀ : Fin n ⊕ Σ _ : Fin n, Fin n := Sum.inl i
  let Sub := K.induce ({v₀}ᶜ : Set (Fin n ⊕ Σ _ : Fin n, Fin n))
  let ψ : Fin n → {D : Sub.ConnectedComponent //
      D.map (Embedding.induce ({v₀}ᶜ : Set _)).toHom = K.connectedComponentMk v₀} := fun j ↦
    ⟨Sub.connectedComponentMk ⟨Sum.inr ⟨i, j⟩, fun h ↦ nomatch h⟩, by
      rw [ConnectedComponent.map_mk, ConnectedComponent.eq]
      exact Adj.reachable
        (((⊤ : SimpleGraph (Fin n)).attachPendants_adj_inr_inl (fun _ ↦ n) ⟨i, j⟩ i).mpr rfl)⟩
  have hψ_inj : Function.Injective ψ := by
    intro j₁ j₂ h
    have hreach : Sub.Reachable ⟨Sum.inr ⟨i, j₁⟩, fun h ↦ nomatch h⟩
        ⟨Sum.inr ⟨i, j₂⟩, fun h ↦ nomatch h⟩ :=
      ConnectedComponent.exact (congrArg Subtype.val h)
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ =>
      exfalso
      change K.Adj (Sum.inr ⟨i, j₁⟩) w.1 at hadj
      rcases hw : w.1 with u | q
      · rw [hw, attachPendants_adj_inr_inl] at hadj
        exact w.2 (hw.trans (congrArg Sum.inl hadj))
      · rw [hw, attachPendants_adj_inr_inr] at hadj
        exact hadj
  rw [K.vertexAdhesion_eq_natCard_fiber v₀]
  calc
    n = Nat.card (Fin n) := (Nat.card_fin n).symm
    _ ≤ _ := Nat.card_le_card_of_injective ψ hψ_inj

private lemma exists_adhesion_neighbors {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ S : Finset V, G.vertexAdhesion v ≤ S.card ∧
      (∀ u ∈ S, G.Adj v u) ∧
      (∀ ⦃u₁ u₂ : V⦄, u₁ ∈ S → u₂ ∈ S → u₁ ≠ u₂ →
        ∀ (hu₁ : u₁ ∈ ({v}ᶜ : Set V)) (hu₂ : u₂ ∈ ({v}ᶜ : Set V)),
          ¬ (G.induce ({v}ᶜ : Set V)).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩) := by
  classical
  let Sub := G.induce ({v}ᶜ : Set V)
  let Fib := {D : Sub.ConnectedComponent //
    D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v}
  have hex : ∀ d : Fib, ∃ u : V, ∃ (hvu : G.Adj v u),
      Sub.connectedComponentMk ⟨u, Set.mem_compl_singleton_iff.mpr hvu.ne'⟩ = d.1 := by
    rintro ⟨D, hD⟩
    obtain ⟨x, hx⟩ := D.exists_rep
    change Sub.connectedComponentMk x = D at hx
    have hreach : G.Reachable x.1 v := by
      apply ConnectedComponent.exact
      rw [← hD, ← hx, ConnectedComponent.map_mk]
      rfl
    obtain ⟨p⟩ := hreach
    let T : Set V := {y : V | ∃ hy : y ∈ ({v}ᶜ : Set V), Sub.connectedComponentMk ⟨y, hy⟩ = D}
    have hxT : x.1 ∈ T := ⟨x.2, hx⟩
    have hvT : v ∉ T := fun ⟨hy, _⟩ ↦ hy rfl
    obtain ⟨dart, -, hdT, hdnotT⟩ := p.exists_boundary_dart T hxT hvT
    have hdv : dart.snd = v := by
      by_contra hne
      have hmem : dart.snd ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hne
      obtain ⟨_, hdD⟩ := hdT
      exact hdnotT ⟨hmem, by rw [← hdD, ConnectedComponent.eq]; exact Adj.reachable dart.adj.symm⟩
    have hvu : G.Adj v dart.fst := hdv ▸ dart.adj.symm
    obtain ⟨_, hdD⟩ := hdT
    exact ⟨dart.fst, hvu, hdD⟩
  choose fn hfn_adj hfn_comp using hex
  have hfn_inj : Function.Injective fn := fun d₁ d₂ h ↦ by
    apply Subtype.ext
    rw [← hfn_comp d₁, ← hfn_comp d₂]
    congr 1
    exact Subtype.ext h
  let _ : Fintype Fib := Fintype.ofFinite Fib
  let S : Finset V := Finset.univ.image fn
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [G.vertexAdhesion_eq_natCard_fiber v, Nat.card_eq_fintype_card,
      Finset.card_image_of_injective _ hfn_inj, Finset.card_univ]
  · intro u hu
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hu
    exact hfn_adj d
  · intro u₁ u₂ hu₁ hu₂ hne hu₁' hu₂' hreach
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hu₂
    have hd : d₁ = d₂ := Subtype.ext <| by
      rw [← hfn_comp d₁, ← hfn_comp d₂, ConnectedComponent.eq]
      exact hreach
    exact hne (congrArg fn hd)

private lemma embed_attachPendants_top {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (c : Fin n ↪ V) (leaf : Fin n → Fin n ↪ V)
    (hc_leaf_ne : ∀ i₁ i₂ j, c i₁ ≠ leaf i₂ j)
    (hleaf_inj : ∀ i₁ i₂ j₁ j₂, leaf i₁ j₁ = leaf i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hc_clique : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → G.Adj (c i₁) (c i₂))
    (hc_adj : ∀ i j : Fin n, G.Adj (c i) (leaf i j))
    (hc_nadj : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≠ i₂ → ∀ j : Fin n, ¬ G.Adj (c i₁) (leaf i₂ j))
    (hleaf_ind : ∀ i₁ i₂ j₁ j₂, ¬ G.Adj (leaf i₁ j₁) (leaf i₂ j₂)) :
    ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)) ⊴ G := by
  let φ : (Fin n ⊕ Σ _ : Fin n, Fin n) → V :=
    Sum.elim c (fun p ↦ leaf p.1 p.2)
  have hφ_inj : Function.Injective φ := by
    rintro (i₁ | ⟨i₁, j₁⟩) (i₂ | ⟨i₂, j₂⟩) h
    · exact congrArg Sum.inl (c.injective h)
    · exact absurd h (hc_leaf_ne i₁ i₂ j₂)
    · exact absurd h.symm (hc_leaf_ne i₂ i₁ j₁)
    · obtain ⟨hi, hj⟩ := hleaf_inj i₁ i₂ j₁ j₂ h
      subst hi; subst hj; rfl
  refine ⟨{
    toFun := φ
    inj' := hφ_inj
    map_rel_iff' := fun {x y} ↦ by
      rcases x with i₁ | ⟨i₁, j₁⟩ <;> rcases y with i₂ | ⟨i₂, j₂⟩
      · change G.Adj (c i₁) (c i₂) ↔
          ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).Adj (Sum.inl i₁) (Sum.inl i₂)
        rw [attachPendants_adj_inl_inl, top_adj]
        exact ⟨fun h heq ↦ G.ne_of_adj h (congrArg c heq), fun hne ↦ hc_clique hne⟩
      · change G.Adj (c i₁) (leaf i₂ j₂) ↔
          ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).Adj
            (Sum.inl i₁) (Sum.inr ⟨i₂, j₂⟩)
        rw [attachPendants_adj_inl_inr]
        by_cases hi : i₁ = i₂
        · subst hi; exact ⟨fun _ ↦ rfl, fun _ ↦ hc_adj i₁ j₂⟩
        · exact ⟨fun hG ↦ absurd hG (hc_nadj hi j₂), fun h ↦ absurd h hi⟩
      · change G.Adj (leaf i₁ j₁) (c i₂) ↔
          ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).Adj
            (Sum.inr ⟨i₁, j₁⟩) (Sum.inl i₂)
        rw [attachPendants_adj_inr_inl]
        by_cases hi : i₂ = i₁
        · subst hi; exact ⟨fun _ ↦ rfl, fun _ ↦ (hc_adj i₂ j₁).symm⟩
        · exact ⟨fun hG ↦ absurd hG.symm (hc_nadj hi j₁), fun h ↦ absurd h hi⟩
      · change G.Adj (leaf i₁ j₁) (leaf i₂ j₂) ↔
          ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).Adj
            (Sum.inr ⟨i₁, j₁⟩) (Sum.inr ⟨i₂, j₂⟩)
        rw [attachPendants_adj_inr_inr]
        exact ⟨fun hG ↦ hleaf_ind i₁ i₂ j₁ j₂ hG, False.elim⟩ }⟩

/-- Characterization of forbidden families $\mathcal{H}$ with uniformly bounded count of
high-adhesion vertices: there exist constants $c_1, c_2$ such that
$\#\{v \in V(G) : \mathrm{adh}(v) \ge c_1\} < c_2$ for every finite $\mathcal{H}$-free graph $G$
if and only if $\mathcal{H} \le \{nK_{1,n}, K_n^n\}$ for some integer $n \ge 1$. -/
theorem bounded_large_vertexAdhesion_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | c₁ ≤ G.vertexAdhesion v}.ncard < c₂) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeAdhesionForbiddenFamily n) := by
  classical
  constructor
  · rintro ⟨c₁, c₂, hc⟩
    let n := c₁ + c₂ + 2
    refine ⟨n, by omega, ?_⟩
    rw [largeAdhesionForbiddenFamily_def, familyLe_insert_right, familyLe_singleton_right]
    refine ⟨?_, ?_⟩
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      let S := (⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)
      let G₀ := uliftGraph.{u} S
      have e₀ : G₀ ≃g S := uliftGraphIso.{u} S
      have hlt := hc G₀ ((isFamilyFree_congr e₀).mpr hfree)
      rw [ncard_setOf_le_congr e₀.symm.toEquiv (fun x ↦ e₀.symm.vertexAdhesion_eq x) c₁] at hlt
      let emb : Fin n ↪ Fin n × (Fin 1 ⊕ Fin n) :=
        ⟨fun i ↦ (i, Sum.inl 0), fun i₁ i₂ h ↦ (Prod.mk.inj h).1⟩
      have hge : n ≤ {x : Fin n × (Fin 1 ⊕ Fin n) | c₁ ≤ S.vertexAdhesion x}.ncard :=
        le_ncard_of_embedding emb fun i ↦ by
          change c₁ ≤ S.vertexAdhesion (i, Sum.inl 0)
          rw [vertexAdhesion_disjointStars_center]
          omega
      omega
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      let K := ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))
      let G₁ := uliftGraph.{u} K
      have e₁ : G₁ ≃g K := uliftGraphIso.{u} K
      have hlt := hc G₁ ((isFamilyFree_congr e₁).mpr hfree)
      rw [ncard_setOf_le_congr e₁.symm.toEquiv (fun x ↦ e₁.symm.vertexAdhesion_eq x) c₁] at hlt
      have hge : n ≤ {x : Fin n ⊕ Σ _ : Fin n, Fin n | c₁ ≤ K.vertexAdhesion x}.ncard :=
        le_ncard_of_embedding Function.Embedding.inl fun i ↦ by
          change c₁ ≤ K.vertexAdhesion (Sum.inl i)
          have h : n ≤ K.vertexAdhesion (Sum.inl i) := le_vertexAdhesion_attachPendants_top n i
          omega
      omega
  · rintro ⟨n, _, hle⟩
    let N₂ := cliqueRamsey n n
    let N₃ := n + N₂
    let N₁ := N₂ * N₃ + N₂
    refine ⟨N₁, N₂ + 1, fun {V} _ G hfree ↦ ?_⟩
    have hfreeA : IsFamilyFree (largeAdhesionForbiddenFamily n) G := hle.isFamilyFree hfree
    have hnS : G.IsInducedSubgraphFree
        ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) :=
      hfreeA.free_of_mem_pack (by simp [largeAdhesionForbiddenFamily_def])
    have hKnn : G.IsInducedSubgraphFree
        ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)) :=
      hfreeA.free_of_mem_pack (by simp [largeAdhesionForbiddenFamily_def])
    by_contra hge
    push Not at hge
    have hge' : N₂ ≤ {v : V | N₁ ≤ G.vertexAdhesion v}.ncard := by omega
    obtain ⟨v, hv_adh⟩ := exists_emb_of_le_ncard hge'
    choose S hS_card hS_adj hS_sep using fun i : Fin N₂ ↦ exists_adhesion_neighbors G (v i)
    have hcard_S : ∀ i : Fin N₂, N₂ * N₃ + N₂ ≤ (S i).card :=
      fun i ↦ (hv_adh i).trans (hS_card i)
    obtain ⟨w, hw_mem, hw_ne_v, hw_inj⟩ :=
      exists_disjoint_blocks_in_finsets v S hcard_S N₂ le_rfl
    have hw_adj : ∀ i : Fin N₂, ∀ j : Fin N₃, G.Adj (v i) (w i j) :=
      fun i j ↦ hS_adj i (w i j) (hw_mem i j)
    have hw_sep : ∀ i : Fin N₂, ∀ ⦃j₁ j₂ : Fin N₃⦄, j₁ ≠ j₂ →
        ¬ (G.induce ({v i}ᶜ : Set V)).Reachable
          ⟨w i j₁, fun h ↦ hw_ne_v i i j₁ h⟩
          ⟨w i j₂, fun h ↦ hw_ne_v i i j₂ h⟩ := fun i j₁ j₂ hj ↦
      hS_sep i (hw_mem i j₁) (hw_mem i j₂) ((w i).injective.ne hj) _ _
    have hw_ind_same : ∀ i : Fin N₂, ∀ ⦃j₁ j₂ : Fin N₃⦄, j₁ ≠ j₂ →
        ¬ G.Adj (w i j₁) (w i j₂) := fun i j₁ j₂ hj hadj ↦
      hw_sep i hj (Adj.reachable hadj)
    let Touch (i i' : Fin N₂) (j : Fin N₃) : Prop :=
      G.Adj (w i j) (v i') ∨ ∃ k : Fin N₃, G.Adj (w i j) (w i' k)
    have htouch_sub : ∀ i i' : Fin N₂, i ≠ i' →
        ∀ j₁ j₂ : Fin N₃, Touch i i' j₁ → Touch i i' j₂ → j₁ = j₂ := by
      intro i i' hii' j₁ j₂ ht₁ ht₂
      by_contra hj_ne
      let Sub_i := G.induce ({v i}ᶜ : Set V)
      let vi'_sub : ({v i}ᶜ : Set V) := ⟨v i', fun h ↦ hii' (v.injective h.symm)⟩
      have hreach_vi' : ∀ j : Fin N₃, Touch i i' j →
          Sub_i.Reachable ⟨w i j, fun h ↦ hw_ne_v i i j h⟩ vi'_sub := by
        intro j htj
        rcases htj with hadj_v | ⟨k, hadj_w⟩
        · exact Adj.reachable hadj_v
        · let wk_sub : ({v i}ᶜ : Set V) := ⟨w i' k, fun h ↦ hw_ne_v i i' k h⟩
          have h1 : Sub_i.Adj ⟨w i j, fun h ↦ hw_ne_v i i j h⟩ wk_sub := hadj_w
          have h2 : Sub_i.Adj wk_sub vi'_sub := (hw_adj i' k).symm
          exact h1.reachable.trans h2.reachable
      exact hw_sep i hj_ne ((hreach_vi' j₁ ht₁).trans (hreach_vi' j₂ ht₂).symm)
    have hex_good : ∀ i : Fin N₂, ∃ g : Fin n ↪ Fin N₃,
        ∀ j : Fin n, ∀ i' : Fin N₂, i ≠ i' → ¬ Touch i i' (g j) := by
      intro i
      let Bad : Finset (Fin N₃) :=
        (Finset.univ.erase i).biUnion (fun i' ↦ Finset.univ.filter (fun j ↦ Touch i i' j))
      have hBad_le : Bad.card ≤ N₂ := by
        calc
          Bad.card ≤ ∑ i' ∈ Finset.univ.erase i,
              (Finset.univ.filter (fun j : Fin N₃ ↦ Touch i i' j)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _i' ∈ Finset.univ.erase i, 1 := by
            refine Finset.sum_le_sum fun i' hi' ↦ ?_
            have hii' : i ≠ i' := (Finset.ne_of_mem_erase hi').symm
            exact Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
              htouch_sub i i' hii' j₁ j₂ (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
          _ = (Finset.univ.erase i).card := by simp
          _ ≤ (Finset.univ : Finset (Fin N₂)).card :=
            Finset.card_le_card (Finset.erase_subset i Finset.univ)
          _ = N₂ := Finset.card_fin N₂
      let Good : Finset (Fin N₃) := Finset.univ \ Bad
      have hGood_card : n ≤ Good.card := by
        have hsdiff : (Finset.univ : Finset (Fin N₃)).card - Bad.card ≤ Good.card :=
          Finset.le_card_sdiff Bad (Finset.univ : Finset (Fin N₃))
        rw [Finset.card_fin] at hsdiff
        have hN₃_eq : N₃ = n + N₂ := rfl
        omega
      have hGood_coe : Fintype.card Good = Good.card := Fintype.card_coe Good
      let g : Fin n ↪ Fin N₃ :=
        ((Fin.castLEEmb (hGood_card.trans_eq hGood_coe.symm)).trans
          (Fintype.equivFin Good).symm.toEmbedding).trans (Function.Embedding.subtype _)
      refine ⟨g, fun j i' hii' htouch ↦ ?_⟩
      have hmemG : g j ∈ Good :=
        ((Fintype.equivFin Good).symm (Fin.castLEEmb (hGood_card.trans_eq hGood_coe.symm) j)).2
      have hmemB : g j ∈ Bad := Finset.mem_biUnion.mpr
        ⟨i', Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch⟩⟩
      exact (Finset.mem_sdiff.mp hmemG).2 hmemB
    choose g hg_clean using hex_good
    let u : Fin N₂ → Fin n ↪ V := fun i ↦ (g i).trans (w i)
    have hu_adj : ∀ i : Fin N₂, ∀ j : Fin n, G.Adj (v i) (u i j) := fun i j ↦ hw_adj i (g i j)
    have hu_ne_v : ∀ i₁ i₂ : Fin N₂, ∀ j : Fin n, v i₁ ≠ u i₂ j :=
      fun i₁ i₂ j h ↦ hw_ne_v i₁ i₂ (g i₂ j) h.symm
    have hu_inj : ∀ i₁ i₂ : Fin N₂, ∀ j₁ j₂ : Fin n,
        u i₁ j₁ = u i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := fun i₁ i₂ j₁ j₂ h ↦ by
      obtain ⟨hi, hj⟩ := hw_inj i₁ i₂ (g i₁ j₁) (g i₂ j₂) h
      subst hi
      exact ⟨rfl, (g i₁).injective hj⟩
    have hu_nadj_v : ∀ ⦃i₁ i₂ : Fin N₂⦄, i₁ ≠ i₂ → ∀ j : Fin n, ¬ G.Adj (v i₁) (u i₂ j) :=
      fun i₁ i₂ hi j hadj ↦ hg_clean i₂ j i₁ hi.symm (Or.inl hadj.symm)
    have hu_ind : ∀ i₁ i₂ : Fin N₂, ∀ j₁ j₂ : Fin n, ¬ G.Adj (u i₁ j₁) (u i₂ j₂) := by
      intro i₁ i₂ j₁ j₂ hadj
      by_cases hi : i₁ = i₂
      · subst hi
        by_cases hj : j₁ = j₂
        · subst hj; exact G.loopless.irrefl _ hadj
        · exact hw_ind_same i₁ ((g i₁).injective.ne hj) hadj
      · exact hg_clean i₁ j₁ i₂ hi (Or.inr ⟨g i₂ j₂, hadj⟩)
    rcases exists_clique_or_indep_of_cliqueRamsey G n n v with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact hKnn (embed_attachPendants_top (f.trans v) (fun a ↦ u (f a))
        (fun a₁ a₂ j ↦ hu_ne_v (f a₁) (f a₂) j)
        (fun a₁ a₂ j₁ j₂ h ↦ by
          obtain ⟨hfa, hj⟩ := hu_inj (f a₁) (f a₂) j₁ j₂ h
          exact ⟨f.injective hfa, hj⟩)
        (fun {a₁ a₂} ha ↦ hf a₁ a₂ ha)
        (fun a j ↦ hu_adj (f a) j)
        (fun {a₁ a₂} ha j ↦ hu_nadj_v (f.injective.ne ha) j)
        (fun a₁ a₂ j₁ j₂ ↦ hu_ind (f a₁) (f a₂) j₁ j₂))
    · exact hnS (embed_disjoint_stars (f.trans v) (fun a ↦ u (f a))
        (fun a₁ a₂ j ↦ hu_ne_v (f a₁) (f a₂) j)
        (fun a₁ a₂ j₁ j₂ h ↦ by
          obtain ⟨hfa, hj⟩ := hu_inj (f a₁) (f a₂) j₁ j₂ h
          exact ⟨f.injective hfa, hj⟩)
        (fun {a₁ a₂} ha ↦ hf a₁ a₂ ha)
        (fun a j ↦ hu_adj (f a) j)
        (fun {a₁ a₂} ha j ↦ hu_nadj_v (f.injective.ne ha) j)
        (fun a₁ a₂ j₁ j₂ ↦ hu_ind (f a₁) (f a₂) j₁ j₂))

/-- Uniform boundedness of the vertex-adhesion $h$-index `vertexHIndex G.vertexAdhesion` across
all finite $\mathcal{H}$-free graphs `G` holds if and only if
$\mathcal{H} \le \{nK_{1,n}, K_n^n\}$ for some integer $n \ge 1$. -/
theorem bounded_vertexAdhesion_vertexHIndex_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → vertexHIndex G.vertexAdhesion ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeAdhesionForbiddenFamily n) := by
  have h12 :
      (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → vertexHIndex G.vertexAdhesion ≤ c) ↔
      (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → {v : V | c₁ ≤ G.vertexAdhesion v}.ncard < c₂) := by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c + 1, c + 1, fun G hfree ↦ vertexHIndex_le_iff.mp (hc G hfree)⟩
    · rintro ⟨c₁, c₂, hc⟩
      refine ⟨c₁ + c₂, fun {V} _ G hfree ↦ vertexHIndex_le_iff.mpr ?_⟩
      have hsub : {v : V | c₁ + c₂ + 1 ≤ G.vertexAdhesion v} ⊆
          {v : V | c₁ ≤ G.vertexAdhesion v} :=
        fun _ (hv : c₁ + c₂ + 1 ≤ _) ↦ show c₁ ≤ _ by omega
      exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) ((hc G hfree).trans_le (by omega))
  exact h12.trans (bounded_large_vertexAdhesion_iff.{u} ℋ)

/-- Complete graphs $K_m$ are $\{2K_{1,2}, K_2^2\}$-free with every vertex having adhesion at most
$1$, while all $m$ vertices have degree $m - 1$ (separating `largeAdhesionForbiddenFamily` from
`largeDegForbiddenFamily`). -/
theorem largeAdhesionForbiddenFamily_two_free_top_separation (m : ℕ) :
    IsFamilyFree (largeAdhesionForbiddenFamily 2) (⊤ : SimpleGraph (Fin m)) ∧
      (∀ v : Fin m, (⊤ : SimpleGraph (Fin m)).vertexAdhesion v ≤ 1) ∧
      ∀ v : Fin m, (⊤ : SimpleGraph (Fin m)).degree v = m - 1 := by
  refine ⟨?_, fun v ↦ ?_, fun v ↦ degree_top_fin m v⟩
  · rw [largeAdhesionForbiddenFamily_def, isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_packFinGraph, isInducedSubgraphFree_packFinGraph]
    refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨g⟩ ↦ ?_⟩
    · have hne : ((0 : Fin 2), (Sum.inl 0 : Fin 1 ⊕ Fin 2)) ≠ (1, Sum.inl 0) := by decide
      have hadj : (⊤ : SimpleGraph (Fin m)).Adj
          (f (0, Sum.inl 0)) (f (1, Sum.inl 0)) := f.injective.ne hne
      have hsrc := f.map_rel_iff.mp hadj
      rw [boxProd_adj] at hsrc
      rcases hsrc with ⟨hbot, _⟩ | ⟨_, h01⟩
      · exact hbot
      · exact absurd h01 (by decide)
    · let p₁ : Fin 2 ⊕ Σ _ : Fin 2, Fin 2 := Sum.inr ⟨0, 0⟩
      let p₂ : Fin 2 ⊕ Σ _ : Fin 2, Fin 2 := Sum.inr ⟨0, 1⟩
      have hne : p₁ ≠ p₂ := by decide
      have hadj : (⊤ : SimpleGraph (Fin m)).Adj (g p₁) (g p₂) := g.injective.ne hne
      exact (attachPendants_adj_inr_inr _ _ _ _).mp (g.map_rel_iff.mp hadj)
  · rw [vertexAdhesion_top]
    exact Nat.min_le_left 1 _

end Papers.arxiv_2305_01909
