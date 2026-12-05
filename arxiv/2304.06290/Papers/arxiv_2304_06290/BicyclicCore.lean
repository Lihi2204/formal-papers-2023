module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.BicyclicCycles

/-!
# Bicyclic 2-Core Classification, Exact Hoffman–Smith Subdivision, and Family Monotonicity

This module develops the extended Dynkin graph $\tilde{D}_{k+4}$, exact internal-path/cycle
subdivision monotonicity, the bicyclic 2-core classification, and iterated subdivision monotonicity
for the three canonical bicyclic base families of Jinwon Choi and Jooyeon Park, *The minimal
spectral radius with given independence number* (`arXiv:2304.06290`), publicly re-exporting
`Papers.arxiv_2304_06290.BicyclicCycles`:

1. **Extended Dynkin tree $\tilde{D}_{k+4}$ and exact Hoffman–Smith subdivision**:
   `tildeD`, `connected_tildeD`, `tildeD_adjSpectralRadius_eq_two`,
   `two_lt_adjSpectralRadius_of_isInternalPath_of_not_iso_tildeD`,
   `adjSpectralRadius_subdivideEdge_lt_of_isInternalPath_of_not_iso_tildeD`, and
   `adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle_of_connected`.
2. **Bicyclic 2-core classification**:
   `exists_spanning_isInB_le`, `exists_twoCore_bicyclic`, `bicyclic_twoCore_classification`, and
   `exists_bicyclic_base_subgraph`.
3. **Iterated subdivision monotonicity for `coalescedCycles`, `thetaBicyclic`, and
   `dumbbellBicyclic`**:
   `adjSpectralRadius_{coalescedCycles,thetaBicyclic,dumbbellBicyclic}_{le,lt}_of_le`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Figure 1,
Lemma 2.5, and Section 3 bicyclic 2-core decomposition).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Extended Dynkin Tree `tildeD` and Exact Internal-Path/Cycle Subdivision -/

section TildeDAndExactSubdivision

/-- The extended Dynkin tree $\tilde{D}_{k+4}$: a path of `k + 1` vertices `Sum.inr i`
(`i : Fin (k + 1)`) together with two pendant leaves `Sum.inl 0, Sum.inl 1` attached to
`Sum.inr 0` and two pendant leaves `Sum.inl 2, Sum.inl 3` attached to `Sum.inr (Fin.last k)`.
For `k ≥ 1`, this is the unique tree of order `k + 5` with an internal path of length `k` and
adjacency spectral radius `2`. -/
def tildeD (k : ℕ) : SimpleGraph (Fin 4 ⊕ Fin (k + 1)) where
  Adj x y := match x, y with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl i, Sum.inr j => (i.1 < 2 ∧ j = 0) ∨ (2 ≤ i.1 ∧ j = Fin.last k)
    | Sum.inr j, Sum.inl i => (i.1 < 2 ∧ j = 0) ∨ (2 ≤ i.1 ∧ j = Fin.last k)
    | Sum.inr i, Sum.inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h
    · omega⟩

theorem tildeD_def (k : ℕ) :
    (tildeD k).Adj = fun x y ↦ match x, y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl i, Sum.inr j => (i.1 < 2 ∧ j = 0) ∨ (2 ≤ i.1 ∧ j = Fin.last k)
      | Sum.inr j, Sum.inl i => (i.1 < 2 ∧ j = 0) ∨ (2 ≤ i.1 ∧ j = Fin.last k)
      | Sum.inr i, Sum.inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  funext x y
  rcases x with i | i <;> rcases y with j | j <;> rfl

/-- Decidable adjacency on `tildeD k`. -/
instance instDecidableRelTildeD (k : ℕ) : DecidableRel (tildeD k).Adj := by
  intro x y
  rcases x with i | i <;> rcases y with j | j <;> rw [tildeD_def] <;> dsimp only <;> infer_instance

@[simp, grind =]
theorem tildeD_adj_inl_inl (k : ℕ) (i j : Fin 4) :
    (tildeD k).Adj (Sum.inl i) (Sum.inl j) ↔ False := Iff.rfl

@[simp, grind =]
theorem tildeD_adj_inl_inr (k : ℕ) (i : Fin 4) (j : Fin (k + 1)) :
    (tildeD k).Adj (Sum.inl i) (Sum.inr j) ↔
      (i.1 < 2 ∧ j = 0) ∨ (2 ≤ i.1 ∧ j = Fin.last k) := Iff.rfl

@[simp, grind =]
theorem tildeD_adj_inr_inl (k : ℕ) (j : Fin (k + 1)) (i : Fin 4) :
    (tildeD k).Adj (Sum.inr j) (Sum.inl i) ↔
      (i.1 < 2 ∧ j = 0) ∨ (2 ≤ i.1 ∧ j = Fin.last k) := Iff.rfl

@[simp, grind =]
theorem tildeD_adj_inr_inr (k : ℕ) (i j : Fin (k + 1)) :
    (tildeD k).Adj (Sum.inr i) (Sum.inr j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

/-- `tildeD k` is connected for every `k : ℕ`. -/
theorem connected_tildeD (k : ℕ) : (tildeD k).Connected := by
  have hreach_inr : ∀ j : Fin (k + 1), (tildeD k).Reachable (Sum.inr 0) (Sum.inr j) := by
    rintro ⟨m, hm⟩
    induction m with
    | zero => exact Reachable.refl _
    | succ m ih =>
      have hadj : (tildeD k).Adj (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨m + 1, hm⟩) := by simp
      exact (ih (by omega)).trans hadj.reachable
  have hreach_zero : ∀ x : Fin 4 ⊕ Fin (k + 1), (tildeD k).Reachable (Sum.inr 0) x := by
    rintro (i | j)
    · by_cases hi : i.1 < 2
      · exact ((tildeD_adj_inr_inl k 0 i).mpr (Or.inl ⟨hi, rfl⟩)).reachable
      · have hadj : (tildeD k).Adj (Sum.inr (Fin.last k)) (Sum.inl i) :=
          (tildeD_adj_inr_inl k _ i).mpr (Or.inr ⟨by omega, rfl⟩)
        exact (hreach_inr (Fin.last k)).trans hadj.reachable
    · exact hreach_inr j
  exact Connected.mk fun x y ↦ (hreach_zero x).symm.trans (hreach_zero y)

/-- The spectral radius of $\tilde{D}_{k+4}$ equals `2` for every `k ≥ 1`, witnessed by the
strictly positive eigenvector assigning `1` to pendant leaves and `2` to path vertices. -/
theorem tildeD_adjSpectralRadius_eq_two {k : ℕ} (hk : 1 ≤ k) :
    (tildeD k).adjSpectralRadius = 2 := by
  let w : Fin 4 ⊕ Fin (k + 1) → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  have hw_nn : ∀ x, 0 ≤ w x := by rintro (i | j) <;> simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inl 0); simp [w] at this
  have hzero_ne_last : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have heig : (tildeD k).adjMatrix ℝ *ᵥ w = (2 : ℝ) • w := by
    ext x
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    rcases x with i | j
    · by_cases hi : i.1 < 2
      · have hnbr : (tildeD k).neighborFinset (Sum.inl i) = {Sum.inr 0} := by
          ext y; simp only [mem_neighborFinset, Finset.mem_singleton]
          rcases y with a | b
          · simp
          · simp [hi, show ¬ (2 ≤ i.1) by omega]
        rw [hnbr]; simp [w]
      · have hnbr : (tildeD k).neighborFinset (Sum.inl i) = {Sum.inr (Fin.last k)} := by
          ext y; simp only [mem_neighborFinset, Finset.mem_singleton]
          rcases y with a | b
          · simp
          · simp [hi, show 2 ≤ i.1 by omega]
        rw [hnbr]; simp [w]
    · by_cases hj0 : j = 0
      · subst hj0
        have hnbr : (tildeD k).neighborFinset (Sum.inr (0 : Fin (k + 1))) =
            {Sum.inl 0, Sum.inl 1, Sum.inr ⟨1, by omega⟩} := by
          ext y
          simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          rcases y with a | b
          · simp only [tildeD_adj_inr_inl, hzero_ne_last, and_false, or_false, and_true,
              Sum.inl.injEq, reduceCtorEq, or_false]
            fin_cases a <;> decide
          · simp only [tildeD_adj_inr_inr, Fin.val_zero, zero_add, reduceCtorEq, false_or,
              Sum.inr.injEq]
            constructor
            · rintro (h | h)
              · exact Fin.ext h.symm
              · exact h.elim
            · rintro rfl; left; rfl
        rw [hnbr, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        norm_num [w]
      · by_cases hjk : j = Fin.last k
        · subst hjk
          have hnbr : (tildeD k).neighborFinset (Sum.inr (Fin.last k)) =
              {Sum.inl 2, Sum.inl 3, Sum.inr ⟨k - 1, by omega⟩} := by
            ext y
            simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases y with a | b
            · simp only [tildeD_adj_inr_inl, hzero_ne_last.symm, and_false, false_or, and_true,
                Sum.inl.injEq, reduceCtorEq, or_false]
              fin_cases a <;> decide
            · simp only [tildeD_adj_inr_inr, Fin.val_last, reduceCtorEq, false_or, Sum.inr.injEq]
              constructor
              · rintro (h | h)
                · have := b.2; omega
                · exact Fin.ext (by dsimp only; omega)
              · rintro rfl; right; dsimp only; omega
          rw [hnbr, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          norm_num [w]
        · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
          have hj_lt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
            (fun h ↦ hjk (Fin.ext h))
          have hnbr : (tildeD k).neighborFinset (Sum.inr j) =
              {Sum.inr ⟨j.1 - 1, by omega⟩, Sum.inr ⟨j.1 + 1, by omega⟩} := by
            ext y
            simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            rcases y with a | b
            · simp [hj0, hjk]
            · simp only [tildeD_adj_inr_inr, Sum.inr.injEq]
              constructor
              · rintro (h | h)
                · right; exact Fin.ext (by dsimp only; omega)
                · left; exact Fin.ext (by dsimp only; omega)
              · rintro (rfl | rfl)
                · right; dsimp only; omega
                · left; rfl
          rw [hnbr, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
          norm_num [w]
  exact ((connected_tildeD k).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw_nn hw_ne heig).symm

/-- If `G` is connected, contains an internal path `p`, and is not isomorphic to any `tildeD k`
(`k ≥ 1`), then `2 < G.adjSpectralRadius`. -/
theorem two_lt_adjSpectralRadius_of_isInternalPath_of_not_iso_tildeD
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {u v : V} {p : G.Walk u v} (hp : p.IsInternalPath)
    (hnot : ∀ k : ℕ, 1 ≤ k → ¬ Nonempty (G ≃g tildeD k)) :
    2 < G.adjSpectralRadius := by
  classical
  rw [Walk.isInternalPath_def] at hp
  obtain ⟨hp_path, hk1, hdegu, hdegv, _⟩ := hp
  by_cases hTree : G.IsTree
  · have hAcyc : G.IsAcyclic := hTree.2
    set k := p.length
    have hpath_inj : ∀ i j, i ≤ k → j ≤ k → p.getVert i = p.getVert j → i = j :=
      fun i j hi hj h ↦ hp_path.getVert_injOn (by simp; omega) (by simp; omega) h
    have hget0 : p.getVert 0 = u := Walk.getVert_zero p
    have hgetk : p.getVert k = v := Walk.getVert_length p
    have huv : u ≠ v := fun h ↦ by
      have := hpath_inj 0 k (by omega) le_rfl (by rw [hget0, hgetk, h]); omega
    have hu1_adj : G.Adj u (p.getVert 1) := by
      simpa [hget0] using p.adj_getVert_succ (i := 0) (by omega)
    have hv1_adj : G.Adj (p.getVert (k - 1)) v := by
      have hstep := p.adj_getVert_succ (i := k - 1) (by omega)
      rwa [Nat.sub_add_cancel hk1, hgetk] at hstep
    have hcard_u : 2 ≤ (G.neighborFinset u \ {p.getVert 1}).card := by
      have hsub : {p.getVert 1} ⊆ G.neighborFinset u :=
        Finset.singleton_subset_iff.mpr ((mem_neighborFinset G u _).mpr hu1_adj)
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton, card_neighborFinset_eq_degree]
      omega
    have hcard_v : 2 ≤ (G.neighborFinset v \ {p.getVert (k - 1)}).card := by
      have hsub : {p.getVert (k - 1)} ⊆ G.neighborFinset v :=
        Finset.singleton_subset_iff.mpr ((mem_neighborFinset G v _).mpr hv1_adj.symm)
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton, card_neighborFinset_eq_degree]
      omega
    obtain ⟨a₀, ha₀, a₁, ha₁, ha01⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard_u)
    obtain ⟨b₀, hb₀, b₁, hb₁, hb01⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard_v)
    simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at ha₀ ha₁ hb₀ hb₁
    have huniq := isAcyclic_iff_subsingleton_path.mp hAcyc
    have ha_not_p : ∀ a, G.Adj u a → a ≠ p.getVert 1 → ∀ i ≤ k, a ≠ p.getVert i := by
      intro a hua hane1 i hi heq
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [hget0] at heq; exact G.loopless.irrefl u (heq ▸ hua)
      · rcases eq_or_ne i 1 with rfl | hi1
        · exact hane1 heq
        · let q1 : G.Walk u a :=
            (walkOfSeq p.getVert i (fun r hr ↦ p.adj_getVert_succ (by omega))).copy hget0 heq.symm
          have hq1_path : q1.IsPath :=
            walk_isPath_copy (walkOfSeq_isPath p.getVert i _
              (fun r s hr hs h ↦ hpath_inj r s (by omega) (by omega) h)) _ _
          let q2 : G.Walk u a := Walk.cons hua .nil
          have hq2_path : q2.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hua.ne])
          have hpeq : (⟨q1, hq1_path⟩ : G.Path u a) = ⟨q2, hq2_path⟩ := (huniq u a).elim _ _
          have hlen := congrArg (fun x : G.Path u a ↦ x.1.length) hpeq
          simp only [q1, q2, Walk.length_copy, walkOfSeq_length, Walk.length_cons,
            Walk.length_nil] at hlen
          omega
    have hb_not_p : ∀ b, G.Adj v b → b ≠ p.getVert (k - 1) → ∀ i ≤ k, b ≠ p.getVert i := by
      intro b hvb hbne1 i hi heq
      rcases eq_or_ne i k with rfl | hik
      · rw [hgetk] at heq; exact G.loopless.irrefl v (heq ▸ hvb)
      · rcases eq_or_ne i (k - 1) with rfl | hi1
        · exact hbne1 heq
        · have hrev_adj : ∀ r < k - i, G.Adj (p.getVert (k - r)) (p.getVert (k - (r + 1))) := by
            intro r hr
            have hstep := p.adj_getVert_succ (i := k - (r + 1)) (by omega)
            rw [show k - (r + 1) + 1 = k - r by omega] at hstep
            exact hstep.symm
          let q1 : G.Walk v b :=
            (walkOfSeq (fun t ↦ p.getVert (k - t)) (k - i) hrev_adj).copy
              hgetk (by rw [Nat.sub_sub_self hi]; exact heq.symm)
          have hq1_path : q1.IsPath :=
            walk_isPath_copy (walkOfSeq_isPath (fun t ↦ p.getVert (k - t)) (k - i) hrev_adj
              (fun r s hr hs h ↦ by
                have := hpath_inj (k - r) (k - s) (by omega) (by omega) h; omega)) _ _
          let q2 : G.Walk v b := Walk.cons hvb .nil
          have hq2_path : q2.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hvb.ne])
          have hpeq : (⟨q1, hq1_path⟩ : G.Path v b) = ⟨q2, hq2_path⟩ := (huniq v b).elim _ _
          have hlen := congrArg (fun x : G.Path v b ↦ x.1.length) hpeq
          simp only [q1, q2, Walk.length_copy, walkOfSeq_length, Walk.length_cons,
            Walk.length_nil] at hlen
          omega
    have hab_ne : ∀ a b, G.Adj u a → a ≠ p.getVert 1 → G.Adj v b → b ≠ p.getVert (k - 1) →
        a ≠ b := by
      intro a b hua hane1 hvb _ rfl
      have hau : a ≠ u := hua.ne.symm
      have hav : a ≠ v := hvb.ne.symm
      let q2 : G.Walk u v := Walk.cons hua (Walk.cons hvb.symm .nil)
      have hq2_path : q2.IsPath := by
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hav])) ?_
        simp [hau.symm, huv]
      have hpeq : (⟨p, hp_path⟩ : G.Path u v) = ⟨q2, hq2_path⟩ := (huniq u v).elim _ _
      have h1 := congrArg (fun x : G.Path u v ↦ x.1.getVert 1) hpeq
      simp only [q2, Walk.getVert_cons_succ, Walk.getVert_zero] at h1
      exact hane1 h1.symm
    let leaf : Fin 4 → V := ![a₀, a₁, b₀, b₁]
    let fFun : Fin 4 ⊕ Fin (k + 1) → V := Sum.elim leaf (fun i ↦ p.getVert i.1)
    have hf_inj : Function.Injective fFun := by
      rintro (i | i) (j | j) heq
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd heq ha01
        · exact absurd heq (hab_ne a₀ b₀ ha₀.1 ha₀.2 hb₀.1 hb₀.2)
        · exact absurd heq (hab_ne a₀ b₁ ha₀.1 ha₀.2 hb₁.1 hb₁.2)
        · exact absurd heq.symm ha01
        · rfl
        · exact absurd heq (hab_ne a₁ b₀ ha₁.1 ha₁.2 hb₀.1 hb₀.2)
        · exact absurd heq (hab_ne a₁ b₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2)
        · exact absurd heq.symm (hab_ne a₀ b₀ ha₀.1 ha₀.2 hb₀.1 hb₀.2)
        · exact absurd heq.symm (hab_ne a₁ b₀ ha₁.1 ha₁.2 hb₀.1 hb₀.2)
        · rfl
        · exact absurd heq hb01
        · exact absurd heq.symm (hab_ne a₀ b₁ ha₀.1 ha₀.2 hb₁.1 hb₁.2)
        · exact absurd heq.symm (hab_ne a₁ b₁ ha₁.1 ha₁.2 hb₁.1 hb₁.2)
        · exact absurd heq.symm hb01
        · rfl
      · exfalso; fin_cases i
        · exact ha_not_p a₀ ha₀.1 ha₀.2 j.1 (by omega) heq
        · exact ha_not_p a₁ ha₁.1 ha₁.2 j.1 (by omega) heq
        · exact hb_not_p b₀ hb₀.1 hb₀.2 j.1 (by omega) heq
        · exact hb_not_p b₁ hb₁.1 hb₁.2 j.1 (by omega) heq
      · exfalso; fin_cases j
        · exact ha_not_p a₀ ha₀.1 ha₀.2 i.1 (by omega) heq.symm
        · exact ha_not_p a₁ ha₁.1 ha₁.2 i.1 (by omega) heq.symm
        · exact hb_not_p b₀ hb₀.1 hb₀.2 i.1 (by omega) heq.symm
        · exact hb_not_p b₁ hb₁.1 hb₁.2 i.1 (by omega) heq.symm
      · exact congrArg Sum.inr (Fin.ext (hpath_inj i.1 j.1 (by omega) (by omega) heq))
    have hCont : ContainsSubgraph G (tildeD k) := by
      refine containsSubgraph_iff.mpr ⟨⟨fFun, hf_inj⟩, map_embedding_le_iff.mpr fun a b hab ↦ ?_⟩
      have h_inl_inr : ∀ (i : Fin 4) (j : Fin (k + 1)),
          (tildeD k).Adj (Sum.inl i) (Sum.inr j) → G.Adj (leaf i) (p.getVert j.1) := by
        intro i j hij
        rw [tildeD_adj_inl_inr] at hij
        fin_cases i
        · rcases hij with ⟨_, rfl⟩ | ⟨h2, _⟩
          · simpa [leaf, hget0] using ha₀.1.symm
          · exact absurd h2 (by decide)
        · rcases hij with ⟨_, rfl⟩ | ⟨h2, _⟩
          · simpa [leaf, hget0] using ha₁.1.symm
          · exact absurd h2 (by decide)
        · rcases hij with ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact absurd h2 (by decide)
          · simpa [leaf, hgetk] using hb₀.1.symm
        · rcases hij with ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact absurd h2 (by decide)
          · simpa [leaf, hgetk] using hb₁.1.symm
      rcases a with i | i <;> rcases b with j | j
      · exact ((tildeD_adj_inl_inl k i j).mp hab).elim
      · exact h_inl_inr i j hab
      · exact (h_inl_inr j i hab.symm).symm
      · rw [tildeD_adj_inr_inr] at hab
        rcases hab with h1 | h2
        · simpa [fFun, ← h1] using p.adj_getVert_succ (i := i.1) (by omega)
        · simpa [fFun, ← h2] using (p.adj_getVert_succ (i := j.1) (by omega)).symm
    have hlt := adjSpectralRadius_lt_of_containsSubgraph_of_not_iso hConn hCont (hnot k hk1)
    rwa [tildeD_adjSpectralRadius_eq_two hk1] at hlt
  · exact two_lt_adjSpectralRadius_of_not_isTree_of_exists_three_le_degree hConn hTree
      ⟨u, by omega⟩

/-- Subdividing any edge on an internal path of a connected graph `G` not isomorphic to any
$\tilde{D}_{k+4}$ (`k ≥ 1`) strictly decreases `G.adjSpectralRadius`. -/
theorem adjSpectralRadius_subdivideEdge_lt_of_isInternalPath_of_not_iso_tildeD
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {u v : V} {p : G.Walk u v} (hp : p.IsInternalPath)
    (hnot : ∀ k : ℕ, 1 ≤ k → ¬ Nonempty (G ≃g tildeD k))
    {e : Sym2 V} (he : e ∈ p.edges)
    {G' : SimpleGraph (V ⊕ Unit)} (hG'_eq : G' = G.subdivideEdge e)
    [DecidableRel G'.Adj] :
    G'.adjSpectralRadius < G.adjSpectralRadius :=
  adjSpectralRadius_subdivideEdge_lt_of_isInternalPath hConn
    (two_lt_adjSpectralRadius_of_isInternalPath_of_not_iso_tildeD hConn hp hnot) hp he hG'_eq

/-- Subdividing any edge on an internal cycle of any connected graph `G` strictly decreases
`G.adjSpectralRadius`. -/
theorem adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle_of_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) {u : V} {p : G.Walk u u} (hp : p.IsInternalCycle)
    {e : Sym2 V} (he : e ∈ p.edges)
    {G' : SimpleGraph (V ⊕ Unit)} (hG'_eq : G' = G.subdivideEdge e)
    [DecidableRel G'.Adj] :
    G'.adjSpectralRadius < G.adjSpectralRadius := by
  have hp' := (Walk.isInternalCycle_def G p).mp hp
  have hNotTree : ¬ G.IsTree := fun hT ↦ hT.2 p hp'.1
  have hρ2 : 2 < G.adjSpectralRadius :=
    two_lt_adjSpectralRadius_of_not_isTree_of_exists_three_le_degree hConn hNotTree
      ⟨u, by omega⟩
  exact adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle hConn hρ2 hp he hG'_eq

end TildeDAndExactSubdivision

/-! ### 2. Bicyclic 2-Core Classification -/

section BicyclicTwoCore

/-- Every finite connected simple graph `G` with at least `|V| + 1` edges contains a spanning
bicyclic subgraph `H ≤ G`. -/
theorem exists_spanning_isInB_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hEdges : Fintype.card V + 1 ≤ G.edgeFinset.card) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ IsInB H (Fintype.card V) := by
  suffices h : ∀ d : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Connected → Fintype.card V + 1 ≤ K.edgeFinset.card →
      K.edgeFinset.card - (Fintype.card V + 1) = d →
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ K ∧ IsInB H (Fintype.card V) by
    exact h (G.edgeFinset.card - (Fintype.card V + 1)) G hConn hEdges rfl
  intro d
  induction d with
  | zero =>
    intro K _ hKConn hKEdges hd
    exact ⟨K, ‹_›, le_rfl, ⟨isBicyclic_iff.mpr ⟨hKConn, by omega⟩, rfl⟩⟩
  | succ d ih =>
    classical
    intro K _ hKConn hKEdges hd
    have hNotAcyc : ¬ K.IsAcyclic :=
      not_isAcyclic_of_card_le_card_edgeFinset hKConn (by omega)
    rw [isAcyclic_iff_forall_isBridge] at hNotAcyc
    push Not at hNotAcyc
    obtain ⟨e, heSet, hnb⟩ := hNotAcyc
    let K' := K.deleteEdges {e}
    have hK'Conn : K'.Connected := hKConn.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hK'le : K' ≤ K := deleteEdges_le _
    have hK'edges : K'.edgeFinset = K.edgeFinset.erase e := by
      ext x
      simp only [K', mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_erase, and_comm]
    have hK'card : K'.edgeFinset.card = K.edgeFinset.card - 1 := by
      rw [hK'edges, Finset.card_erase_of_mem (mem_edgeFinset.mpr heSet)]
    obtain ⟨H, instH, hHK', hHinB⟩ :=
      ih K' hK'Conn (by omega) (by omega)
    exact ⟨H, instH, hHK'.trans hK'le, hHinB⟩

/-- Every bicyclic graph `G` contains an induced bicyclic 2-core (every vertex has degree at least
`2`). -/
theorem exists_twoCore_bicyclic.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBic : G.IsBicyclic) :
    ∃ (S : Set V) (_ : Fintype S),
      (G.induce S).Connected ∧ (G.induce S).IsBicyclic ∧ ∀ v : S, 2 ≤ (G.induce S).degree v := by
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W = n → K.IsBicyclic →
      ∃ (S : Set W) (_ : Fintype S),
        (K.induce S).Connected ∧ (K.induce S).IsBicyclic ∧ ∀ v : S, 2 ≤ (K.induce S).degree v by
    exact h (Fintype.card V) G rfl hBic
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro W _ K _ hcard hKBic
    have hKConn : K.Connected := (isBicyclic_iff.mp hKBic).1
    have hKCyc : ¬ K.IsAcyclic := hKBic.not_isAcyclic
    by_cases hPend : ∃ v : W, K.IsPendant v
    · obtain ⟨v, hv⟩ := hPend
      have hcard_lt : Fintype.card K.nonPendantSet < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_of_notMem (b := v) Subtype.val Subtype.val_injective ?_
        rintro ⟨⟨x, hx⟩, hxv⟩
        dsimp only at hxv
        subst hxv
        exact (mem_nonPendantSet_iff.mp hx) hv
      obtain ⟨T, instT, hTConn, hTBic, hTMin⟩ :=
        ih (Fintype.card K.nonPendantSet) hcard_lt K.deletePendants rfl hKBic.deletePendants
      let S : Set W := Subtype.val '' T
      let eqv : T ≃ S :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := y.2; exact ha ▸ a.2⟩, by
            obtain ⟨a, haT, ha⟩ := y.2
            have ha_eq : a = ⟨y.1, ha ▸ a.2⟩ := Subtype.ext ha
            exact ha_eq ▸ haT⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun y ↦ Subtype.ext rfl }
      let _instS : Fintype S := Fintype.ofEquiv T eqv
      let iso : (K.deletePendants).induce T ≃g K.induce S :=
        { toEquiv := eqv
          map_rel_iff' := Iff.rfl }
      refine ⟨S, _instS, iso.connected_iff.mp hTConn, iso.isBicyclic_iff.mp hTBic, fun u ↦ ?_⟩
      have hdeg := iso.degree_eq (iso.symm u)
      rw [iso.apply_symm_apply] at hdeg
      rw [hdeg]
      exact hTMin (iso.symm u)
    · push Not at hPend
      let iso : K.induce (Set.univ : Set W) ≃g K :=
        { toEquiv := Equiv.Set.univ W
          map_rel_iff' := Iff.rfl }
      refine ⟨Set.univ, inferInstance, iso.connected_iff.mpr hKConn,
        iso.isBicyclic_iff.mpr hKBic, fun u ↦ ?_⟩
      rw [← iso.degree_eq u]
      exact two_le_degree_of_mem_nonPendantSet hKConn hKCyc (mem_nonPendantSet_iff.mpr (hPend u.1))

/-- Every bicyclic 2-core (connected bicyclic graph with minimum degree at least `2`) is isomorphic
to a coalesced-cycles graph `C(m, q)`, a theta graph `P(m, p, q)`, or a dumbbell graph
`B(m, p, q)`. -/
theorem bicyclic_twoCore_classification {V : Type*} [Fintype V] {K : SimpleGraph V}
    [DecidableRel K.Adj] (hConn : K.Connected) (hBic : K.IsBicyclic)
    (hMin : ∀ v : V, 2 ≤ K.degree v) :
    (∃ m q, 3 ≤ m ∧ 3 ≤ q ∧ Nonempty (K ≃g coalescedCycles m q)) ∨
    (∃ m p q, IsValidThetaParams m p q ∧ Nonempty (K ≃g thetaBicyclic m p q)) ∨
    (∃ m p q, 3 ≤ m ∧ 1 ≤ p ∧ 3 ≤ q ∧ Nonempty (K ≃g dumbbellBicyclic m p q)) := by
  classical
  have hEdges : K.edgeFinset.card = Fintype.card V + 1 := (isBicyclic_iff.mp hBic).2
  have hHand := sum_degrees_eq_twice_card_edges K
  have hExcess : ∑ v : V, (K.degree v - 2) = 2 := by
    have hsplit : ∑ v : V, (K.degree v - 2) + ∑ _v : V, 2 = ∑ v : V, K.degree v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hMin v)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsplit
    omega
  let B := {v : V // 3 ≤ K.degree v}
  have hSumB : ∑ b : B, (K.degree b.1 - 2) = 2 := by
    have hsub : ∑ b : B, (K.degree b.1 - 2) =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ K.degree v), (K.degree v - 2) :=
      (Finset.sum_subtype (Finset.univ.filter fun v : V ↦ 3 ≤ K.degree v)
        (fun v ↦ by simp) (fun v ↦ K.degree v - 2)).symm
    have hfull : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ K.degree v), (K.degree v - 2) =
        ∑ v : V, (K.degree v - 2) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnv
      omega
    exact hsub.trans (hfull.trans hExcess)
  have hBcard_ge : 1 ≤ Fintype.card B := by
    by_contra h0
    have hB0 : Fintype.card B = 0 := by omega
    have _ : IsEmpty B := Fintype.card_eq_zero_iff.mp hB0
    simp at hSumB
  have hBcard_le : Fintype.card B ≤ 2 := by
    have hle : ∑ _b : B, 1 ≤ ∑ b : B, (K.degree b.1 - 2) :=
      Finset.sum_le_sum fun b _ ↦ by have := b.2; omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hSumB] at hle
    exact hle
  have hBranch : ∃ v : V, 3 ≤ K.degree v := by
    have _ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
    exact ⟨(Classical.arbitrary B).1, (Classical.arbitrary B).2⟩
  obtain ⟨m, src, dst, len, hValid, hDeg, _, ⟨eIso⟩⟩ :=
    exists_iso_chainGraph hConn hMin hBranch
  obtain ⟨hPos, hLoop, hPar⟩ := isSimpleSubdivision_iff.mp hValid
  have hSumDegB : ∑ b : B, K.degree b.1 = 2 * m := by
    have h1 : ∑ b : B, K.degree b.1 =
        ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ src e = b).card +
        ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ dst e = b).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ (hDeg b).symm
    have hsrc_sum :
        ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ src e = b).card = m := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := src) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hdst_sum :
        ∑ b : B, (Finset.univ.filter fun e : Fin m ↦ dst e = b).card = m := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := dst) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    omega
  have hSumDegB2 : ∑ b : B, K.degree b.1 = 2 + 2 * Fintype.card B := by
    have hsplit : ∑ b : B, (K.degree b.1 - 2) + ∑ _b : B, 2 = ∑ b : B, K.degree b.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ Nat.sub_add_cancel (by have := b.2; omega)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hSumB] at hsplit
    omega
  have hm_eq : m = Fintype.card B + 1 := by omega
  rcases eq_or_lt_of_le hBcard_le with hB2 | hB1_lt
  · -- Case `|B| = 2`, `m = 3`, both branch vertices have degree `3`.
    right
    have hm3 : m = 3 := by omega
    let eB : B ≃ Fin 2 := Fintype.equivFinOfCardEq hB2
    let b₀ : B := eB.symm 0
    let b₁ : B := eB.symm 1
    have hb01 : b₀ ≠ b₁ := fun h ↦ by
      have := eB.symm.injective h; exact absurd this (by decide)
    have hB_cases : ∀ b : B, b = b₀ ∨ b = b₁ := fun b ↦ by
      by_cases h0 : eB b = 0
      · left; exact eB.injective (by simp [b₀, h0])
      · right
        have h1 : eB b = 1 := by
          have hlt := (eB b).2
          have hne0 : (eB b).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          exact Fin.ext (by omega)
        exact eB.injective (by simp [b₁, h1])
    have hDeg3 : ∀ b : B, K.degree b.1 = 3 := fun b ↦ by
      have hge : 1 ≤ K.degree b.1 - 2 := by have := b.2; omega
      have hother : 1 ≤ ∑ x ∈ Finset.univ.erase b, (K.degree x.1 - 2) := by
        have hcard_er : (Finset.univ.erase b).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hB2]
        have hle1 : (Finset.univ.erase b).card ≤
            ∑ x ∈ Finset.univ.erase b, (K.degree x.1 - 2) := by
          simpa using Finset.sum_le_sum (s := Finset.univ.erase b)
            (f := fun _ ↦ 1) (g := fun x : B ↦ K.degree x.1 - 2)
            fun x _ ↦ by have := x.2; omega
        omega
      have hadd := Finset.add_sum_erase Finset.univ (fun x : B ↦ K.degree x.1 - 2)
        (Finset.mem_univ b)
      omega
    let S0 := Finset.univ.filter fun e : Fin m ↦ src e = b₀ ∧ dst e = b₀
    let S1 := Finset.univ.filter fun e : Fin m ↦ src e = b₁ ∧ dst e = b₁
    let SN := Finset.univ.filter fun e : Fin m ↦ src e ≠ dst e
    have hPart : S0.card + S1.card + SN.card = 3 := by
      have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦
        hb01 (h0.1.symm.trans h1.1)
      have hdisj01N : Disjoint (S0 ∪ S1) SN := by
        rw [Finset.disjoint_left]
        intro e he hN
        simp only [S0, S1, SN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at he hN
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hN (h1.trans h2.symm)
      have hunion : (S0 ∪ S1) ∪ SN = Finset.univ := by
        ext e
        simp only [S0, S1, SN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases hB_cases (src e) with hs | hs <;> rcases hB_cases (dst e) with hd | hd
        · exact Or.inl (Or.inl ⟨hs, hd⟩)
        · exact Or.inr (by rw [hs, hd]; exact hb01)
        · exact Or.inr (by rw [hs, hd]; exact hb01.symm)
        · exact Or.inl (Or.inr ⟨hs, hd⟩)
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj01N, Finset.card_union_of_disjoint hdisj01,
        Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hDeg_b0 : 2 * S0.card + SN.card = 3 := by
      have hsrc0 : Finset.univ.filter (fun e : Fin m ↦ src e = b₀) =
          S0 ∪ Finset.univ.filter (fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁) := by
        ext e; simp only [S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hB_cases (dst e) with hd | hd <;> simp [hd, hb01, hb01.symm]
      have hdst0 : Finset.univ.filter (fun e : Fin m ↦ dst e = b₀) =
          S0 ∪ Finset.univ.filter (fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) := by
        ext e; simp only [S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hB_cases (src e) with hs | hs <;> simp [hs, hb01, hb01.symm]
      have hSN_split : SN =
          Finset.univ.filter (fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁) ∪
          Finset.univ.filter (fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) := by
        ext e; simp only [SN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hB_cases (src e) with hs | hs <;> rcases hB_cases (dst e) with hd | hd <;>
          simp [hs, hd, hb01, hb01.symm]
      have hd1 : Disjoint S0 (Finset.univ.filter fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hb01 (h0.2.symm.trans h1.2)
      have hd2 : Disjoint S0 (Finset.univ.filter fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hb01 (h0.1.symm.trans h1.1)
      have hd3 : Disjoint (Finset.univ.filter fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁)
          (Finset.univ.filter fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hb01 (h0.1.symm.trans h1.1)
      have h0 := hDeg b₀
      rw [hDeg3 b₀, hsrc0, hdst0, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2] at h0
      have hNc := congrArg Finset.card hSN_split
      rw [Finset.card_union_of_disjoint hd3] at hNc
      omega
    have hDeg_b1 : 2 * S1.card + SN.card = 3 := by
      have hsrc1 : Finset.univ.filter (fun e : Fin m ↦ src e = b₁) =
          S1 ∪ Finset.univ.filter (fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) := by
        ext e; simp only [S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hB_cases (dst e) with hd | hd <;> simp [hd, hb01, hb01.symm]
      have hdst1 : Finset.univ.filter (fun e : Fin m ↦ dst e = b₁) =
          S1 ∪ Finset.univ.filter (fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁) := by
        ext e; simp only [S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hB_cases (src e) with hs | hs <;> simp [hs, hb01, hb01.symm]
      have hSN_split : SN =
          Finset.univ.filter (fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁) ∪
          Finset.univ.filter (fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) := by
        ext e; simp only [SN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hB_cases (src e) with hs | hs <;> rcases hB_cases (dst e) with hd | hd <;>
          simp [hs, hd, hb01, hb01.symm]
      have hd1 : Disjoint S1 (Finset.univ.filter fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hb01 (h1.2.symm.trans h0.2)
      have hd2 : Disjoint S1 (Finset.univ.filter fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hb01 (h1.1.symm.trans h0.1)
      have hd3 : Disjoint (Finset.univ.filter fun e : Fin m ↦ src e = b₀ ∧ dst e = b₁)
          (Finset.univ.filter fun e : Fin m ↦ src e = b₁ ∧ dst e = b₀) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ hb01 (h0.1.symm.trans h1.1)
      have h1 := hDeg b₁
      rw [hDeg3 b₁, hsrc1, hdst1, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2] at h1
      have hNc := congrArg Finset.card hSN_split
      rw [Finset.card_union_of_disjoint hd3] at hNc
      omega
    have hCases : (S0.card = 0 ∧ S1.card = 0 ∧ SN.card = 3) ∨
        (S0.card = 1 ∧ S1.card = 1 ∧ SN.card = 1) := by omega
    rcases hCases with ⟨hS0, hS1, _⟩ | ⟨hS0, hS1, hSN⟩
    · -- Theta bicyclic `P(a, p, q)`.
      left
      let eE : Fin m ≃ Fin 3 := finCongr hm3
      have hne_all : ∀ e : Fin m, src e ≠ dst e := fun e heq ↦ by
        rcases hB_cases (src e) with hs | hs
        · have : e ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, heq.symm.trans hs⟩
          exact absurd (Finset.card_pos.mpr ⟨e, this⟩) (by omega)
        · have : e ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, heq.symm.trans hs⟩
          exact absurd (Finset.card_pos.mpr ⟨e, this⟩) (by omega)
      have hsym_all : ∀ e : Fin m, s(src e, dst e) = s(b₀, b₁) := fun e ↦ by
        rcases hB_cases (src e) with hs | hs <;> rcases hB_cases (dst e) with hd | hd
        · exact absurd (hs.trans hd.symm) (hne_all e)
        · rw [hs, hd]
        · rw [hs, hd, Sym2.eq_swap]
        · exact absurd (hs.trans hd.symm) (hne_all e)
      let flip : Fin m → Bool := fun e ↦ decide (eB (src e) = 1)
      let a := len (eE.symm 0)
      let p := len (eE.symm 1)
      let q := len (eE.symm 2)
      have hThetaValid : IsValidThetaParams a p q := by
        rw [isValidThetaParams_iff]
        have hpar' : ∀ i j : Fin 3, i ≠ j → len (eE.symm i) = 1 → len (eE.symm j) ≠ 1 := by
          intro i j hij hi hj
          exact hPar (eE.symm i) (eE.symm j) (fun h ↦ hij (eE.symm.injective h)) hi hj
            ((hsym_all _).trans (hsym_all _).symm)
        exact ⟨hPos _, hPos _, hPos _,
          ⟨fun ha1 ↦ ⟨hpar' 0 1 (by decide) ha1, hpar' 0 2 (by decide) ha1⟩,
           fun hp1 ↦ hpar' 1 2 (by decide) hp1⟩⟩
      have hIso2 : chainGraph src dst len ≃g thetaBicyclic a p q := by
        rw [thetaBicyclic_def]
        refine chainGraphReindexIso eB eE flip ?_ ?_ ?_
        · intro e
          by_cases h0 : eE e = 0
          · rw [h0]; simp only [Matrix.cons_val_zero, a]; rw [← h0, eE.symm_apply_apply]
          · by_cases h1 : eE e = 1
            · rw [h1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, p]
              rw [← h1, eE.symm_apply_apply]
            · have h2 : eE e = 2 := by
                have hlt := (eE e).2
                have hn0 : (eE e).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
                have hn1 : (eE e).1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
                exact Fin.ext (by omega)
              rw [h2]; simp only [Matrix.cons_val, q]; rw [← h2, eE.symm_apply_apply]
        · intro e
          dsimp only [flip]
          have hne := hne_all e
          rcases hB_cases (src e) with hs | hs <;> rcases hB_cases (dst e) with hd | hd
          · exact absurd (hs.trans hd.symm) hne
          · simp [hs, b₀]
          · simp [hs, hd, b₀, b₁]
          · exact absurd (hs.trans hd.symm) hne
        · intro e
          dsimp only [flip]
          have hne := hne_all e
          rcases hB_cases (src e) with hs | hs <;> rcases hB_cases (dst e) with hd | hd
          · exact absurd (hs.trans hd.symm) hne
          · simp [hs, hd, b₀, b₁]
          · simp [hs, b₁]
          · exact absurd (hs.trans hd.symm) hne
      exact ⟨a, p, q, hThetaValid, ⟨eIso.trans hIso2⟩⟩
    · -- Dumbbell bicyclic `B(a, p, q)`.
      right
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hS0
      obtain ⟨e₂, he₂⟩ := Finset.card_eq_one.mp hS1
      obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hSN
      have he₀m : src e₀ = b₀ ∧ dst e₀ = b₀ := by
        have hmem : e₀ ∈ S0 := by rw [he₀]; exact Finset.mem_singleton_self e₀
        exact (Finset.mem_filter.mp hmem).2
      have he₂m : src e₂ = b₁ ∧ dst e₂ = b₁ := by
        have hmem : e₂ ∈ S1 := by rw [he₂]; exact Finset.mem_singleton_self e₂
        exact (Finset.mem_filter.mp hmem).2
      have he₁m : src e₁ ≠ dst e₁ := by
        have hmem : e₁ ∈ SN := by rw [he₁]; exact Finset.mem_singleton_self e₁
        exact (Finset.mem_filter.mp hmem).2
      have he01 : e₀ ≠ e₁ := fun h ↦ he₁m (h ▸ he₀m.1.trans he₀m.2.symm)
      have he02 : e₀ ≠ e₂ := fun h ↦ hb01 (he₀m.1.symm.trans (h ▸ he₂m.1))
      have he12 : e₁ ≠ e₂ := fun h ↦ he₁m (h ▸ he₂m.1.trans he₂m.2.symm)
      let f3 : Fin 3 → Fin m := ![e₀, e₁, e₂]
      have hf3_inj : Function.Injective f3 := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij he01
        · exact absurd hij he02
        · exact absurd hij.symm he01
        · rfl
        · exact absurd hij he12
        · exact absurd hij.symm he02
        · exact absurd hij.symm he12
        · rfl
      have hf3_bij : Function.Bijective f3 :=
        (Fintype.bijective_iff_injective_and_card f3).mpr ⟨hf3_inj, by simp [hm3]⟩
      let eE : Fin m ≃ Fin 3 := (Equiv.ofBijective f3 hf3_bij).symm
      have heE_cases : ∀ e : Fin m, (e = e₀ ∧ eE e = 0) ∨ (e = e₁ ∧ eE e = 1) ∨
          (e = e₂ ∧ eE e = 2) := by
        intro e
        have he : f3 (eE e) = e := (Equiv.ofBijective f3 hf3_bij).apply_symm_apply e
        by_cases h0 : eE e = 0
        · left; rw [h0] at he; exact ⟨he.symm, h0⟩
        · by_cases h1 : eE e = 1
          · right; left; rw [h1] at he; exact ⟨he.symm, h1⟩
          · right; right
            have h2 : eE e = 2 := by
              have hlt := (eE e).2
              have hn0 : (eE e).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
              have hn1 : (eE e).1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
              exact Fin.ext (by omega)
            rw [h2] at he; exact ⟨he.symm, h2⟩
      let flip : Fin m → Bool := fun e ↦ decide (e = e₁ ∧ eB (src e₁) = 1)
      have hIso2 : chainGraph src dst len ≃g dumbbellBicyclic (len e₀) (len e₁) (len e₂) := by
        rw [dumbbellBicyclic_def]
        refine chainGraphReindexIso eB eE flip ?_ ?_ ?_
        · intro e
          rcases heE_cases e with ⟨he, h0⟩ | ⟨he, h1⟩ | ⟨he, h2⟩
          · rw [h0, he]; rfl
          · rw [h1, he]; rfl
          · rw [h2, he]; rfl
        · intro e
          rcases heE_cases e with ⟨he, h0⟩ | ⟨he, h1⟩ | ⟨he, h2⟩
          · rw [h0, he]; simp [flip, he01, he₀m.1, b₀]
          · rw [h1, he]; dsimp only [flip]
            rcases hB_cases (src e₁) with hs | hs <;> rcases hB_cases (dst e₁) with hd | hd
            · exact absurd (hs.trans hd.symm) he₁m
            · simp [hs, b₀]
            · simp [hs, hd, b₀, b₁]
            · exact absurd (hs.trans hd.symm) he₁m
          · rw [h2, he]; simp [flip, he12.symm, he₂m.1, b₁]
        · intro e
          rcases heE_cases e with ⟨he, h0⟩ | ⟨he, h1⟩ | ⟨he, h2⟩
          · rw [h0, he]; simp [flip, he01, he₀m.2, b₀]
          · rw [h1, he]; dsimp only [flip]
            rcases hB_cases (src e₁) with hs | hs <;> rcases hB_cases (dst e₁) with hd | hd
            · exact absurd (hs.trans hd.symm) he₁m
            · simp [hs, hd, b₀, b₁]
            · simp [hs, b₁]
            · exact absurd (hs.trans hd.symm) he₁m
          · rw [h2, he]; simp [flip, he12.symm, he₂m.2, b₁]
      exact ⟨len e₀, len e₁, len e₂,
        hLoop e₀ (he₀m.1.trans he₀m.2.symm), hPos e₁,
        hLoop e₂ (he₂m.1.trans he₂m.2.symm), ⟨eIso.trans hIso2⟩⟩
  · -- Case `|B| = 1`, `m = 2`: coalesced cycles `C(a, b)`.
    left
    have hB1 : Fintype.card B = 1 := by omega
    have hm2 : m = 2 := by omega
    let eB : B ≃ Fin 1 := Fintype.equivFinOfCardEq hB1
    let eE : Fin m ≃ Fin 2 := finCongr hm2
    have _ : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let a := len (eE.symm 0)
    let b := len (eE.symm 1)
    have hIso2 : chainGraph src dst len ≃g coalescedCycles a b := by
      rw [coalescedCycles_def]
      refine chainGraphReindexIso eB eE (fun _ ↦ false) ?_ ?_ ?_
      · intro e
        by_cases h0 : eE e = 0
        · rw [h0]; simp only [Matrix.cons_val_zero, a]; rw [← h0, eE.symm_apply_apply]
        · have h1 : eE e = 1 := by
            have hlt := (eE e).2
            have hn0 : (eE e).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
            exact Fin.ext (by omega)
          rw [h1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, b]
          rw [← h1, eE.symm_apply_apply]
      · intro e; exact Subsingleton.elim _ _
      · intro e; exact Subsingleton.elim _ _
    exact ⟨a, b, hLoop _ (Subsingleton.elim _ _), hLoop _ (Subsingleton.elim _ _),
      ⟨eIso.trans hIso2⟩⟩

/-- Every connected graph `G` with at least `|V| + 1` edges contains a subgraph isomorphic to a
coalesced-cycles graph `C(m, q)`, a theta graph `P(m, p, q)`, or a dumbbell graph `B(m, p, q)`. -/
theorem exists_bicyclic_base_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hEdges : Fintype.card V + 1 ≤ G.edgeFinset.card) :
    (∃ m q, 3 ≤ m ∧ 3 ≤ q ∧ ContainsSubgraph G (coalescedCycles m q)) ∨
    (∃ m p q, IsValidThetaParams m p q ∧ ContainsSubgraph G (thetaBicyclic m p q)) ∨
    (∃ m p q, 3 ≤ m ∧ 1 ≤ p ∧ 3 ≤ q ∧ ContainsSubgraph G (dumbbellBicyclic m p q)) := by
  obtain ⟨H, instH, hHG, hHinB⟩ := exists_spanning_isInB_le hConn hEdges
  obtain ⟨S, instS, hSConn, hSBic, hSMin⟩ := exists_twoCore_bicyclic hHinB.1
  have hSsubG : ContainsSubgraph G (H.induce S) :=
    containsSubgraph_iff.mpr
      ⟨Function.Embedding.subtype (· ∈ S), map_embedding_le_iff.mpr fun _ _ hab ↦ hHG hab⟩
  rcases bicyclic_twoCore_classification hSConn hSBic hSMin with
    ⟨m, q, hm, hq, ⟨e⟩⟩ | ⟨m, p, q, hval, ⟨e⟩⟩ | ⟨m, p, q, hm, hp, hq, ⟨e⟩⟩
  · exact Or.inl ⟨m, q, hm, hq, hSsubG.trans (ContainsSubgraph.of_iso e.symm)⟩
  · exact Or.inr (Or.inl ⟨m, p, q, hval, hSsubG.trans (ContainsSubgraph.of_iso e.symm)⟩)
  · exact Or.inr (Or.inr ⟨m, p, q, hm, hp, hq, hSsubG.trans (ContainsSubgraph.of_iso e.symm)⟩)

end BicyclicTwoCore

/-! ### 3. Iterated Subdivision Monotonicity for `C`, `P`, and `B` -/

section SubdivisionMonotonicity

private lemma two_lt_adjSpectralRadius_thetaBicyclic {m p q : ℕ} (h : IsValidThetaParams m p q) :
    2 < (thetaBicyclic m p q).adjSpectralRadius :=
  two_lt_adjSpectralRadius_of_not_isTree_of_exists_three_le_degree
    (connected_thetaBicyclic h)
    (fun hT ↦ (isBicyclic_thetaBicyclic h).not_isAcyclic hT.2)
    ⟨Sum.inl 0, (degree_thetaBicyclic_inl_zero h).ge⟩

private lemma two_lt_adjSpectralRadius_dumbbellBicyclic {m p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    2 < (dumbbellBicyclic m p q).adjSpectralRadius :=
  two_lt_adjSpectralRadius_of_not_isTree_of_exists_three_le_degree
    (connected_dumbbellBicyclic hm hp hq)
    (fun hT ↦ (isBicyclic_dumbbellBicyclic hm hp hq).not_isAcyclic hT.2)
    ⟨Sum.inl 0, (degree_dumbbellBicyclic_inl_zero hm hp hq).ge⟩

private lemma adjSpectralRadius_coalescedCycles_succ_first_lt {m q : ℕ}
    (hm : 3 ≤ m) (hq : 3 ≤ q) :
    (coalescedCycles (m + 1) q).adjSpectralRadius < (coalescedCycles m q).adjSpectralRadius := by
  classical
  obtain ⟨u, v, c, _, hmem, hc, ⟨e⟩⟩ := exists_subdivideEdge_iso_coalescedCycles_succ_first hm hq
  rw [← e.adjSpectralRadius_eq]
  exact adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle_of_connected
    (connected_coalescedCycles hm hq) hc hmem rfl

private lemma adjSpectralRadius_coalescedCycles_le_first {m m' q : ℕ}
    (hm : 3 ≤ m) (hq : 3 ≤ q) (h : m ≤ m') :
    (coalescedCycles m' q).adjSpectralRadius ≤ (coalescedCycles m q).adjSpectralRadius :=
  Nat.le_induction le_rfl (fun k hmk ih ↦
    le_trans (le_of_lt (adjSpectralRadius_coalescedCycles_succ_first_lt (by omega) hq)) ih) m' h

private lemma adjSpectralRadius_coalescedCycles_lt_first {m m' q : ℕ}
    (hm : 3 ≤ m) (hq : 3 ≤ q) (h : m < m') :
    (coalescedCycles m' q).adjSpectralRadius < (coalescedCycles m q).adjSpectralRadius :=
  lt_of_le_of_lt (adjSpectralRadius_coalescedCycles_le_first (by omega) hq h)
    (adjSpectralRadius_coalescedCycles_succ_first_lt hm hq)

/-- Monotonicity of `adjSpectralRadius` on `coalescedCycles m q` under lengthening either cycle. -/
theorem adjSpectralRadius_coalescedCycles_le_of_le {m q m' q' : ℕ}
    (hm : 3 ≤ m) (hq : 3 ≤ q) (hmm' : m ≤ m') (hqq' : q ≤ q') :
    (coalescedCycles m' q').adjSpectralRadius ≤ (coalescedCycles m q).adjSpectralRadius := by
  have h1 := adjSpectralRadius_coalescedCycles_le_first hm hq hmm'
  have h2 := adjSpectralRadius_coalescedCycles_le_first hq (by omega : 3 ≤ m') hqq'
  rw [adjSpectralRadius_coalescedCycles_swap q' m',
    adjSpectralRadius_coalescedCycles_swap q m'] at h2
  exact le_trans h2 h1

/-- Strict monotonicity of `adjSpectralRadius` on `coalescedCycles m q` under strictly lengthening
at least one cycle. -/
theorem adjSpectralRadius_coalescedCycles_lt_of_le {m q m' q' : ℕ}
    (hm : 3 ≤ m) (hq : 3 ≤ q) (hmm' : m ≤ m') (hqq' : q ≤ q') (hne : (m, q) ≠ (m', q')) :
    (coalescedCycles m' q').adjSpectralRadius < (coalescedCycles m q).adjSpectralRadius := by
  by_cases hmlt : m < m'
  · have h1 := adjSpectralRadius_coalescedCycles_lt_first hm hq hmlt
    have h2 := adjSpectralRadius_coalescedCycles_le_of_le (m := m') (q := q)
      (by omega : 3 ≤ m') hq le_rfl hqq'
    exact lt_of_le_of_lt h2 h1
  · have hqlt : q < q' := by
      rcases eq_or_lt_of_le hqq' with rfl | hlt
      · have hmm'_eq : m = m' := by omega
        subst hmm'_eq
        exact absurd rfl hne
      · exact hlt
    have h1 := adjSpectralRadius_coalescedCycles_le_first hm hq hmm'
    have h2 := adjSpectralRadius_coalescedCycles_lt_first hq (by omega : 3 ≤ m') hqlt
    rw [adjSpectralRadius_coalescedCycles_swap q' m',
      adjSpectralRadius_coalescedCycles_swap q m'] at h2
    exact lt_of_lt_of_le h2 h1

private lemma adjSpectralRadius_thetaBicyclic_succ_first_lt {m p q : ℕ}
    (h : IsValidThetaParams m p q) :
    (thetaBicyclic (m + 1) p q).adjSpectralRadius < (thetaBicyclic m p q).adjSpectralRadius := by
  classical
  obtain ⟨u, v, w, _, hmem, hw, ⟨e⟩⟩ := exists_subdivideEdge_iso_thetaBicyclic_succ_first h
  rw [← e.adjSpectralRadius_eq]
  exact adjSpectralRadius_subdivideEdge_lt_of_isInternalPath
    (connected_thetaBicyclic h) (two_lt_adjSpectralRadius_thetaBicyclic h) hw hmem rfl

private lemma adjSpectralRadius_thetaBicyclic_le_first {m m' p q : ℕ}
    (hval : IsValidThetaParams m p q) (h : m ≤ m') :
    (thetaBicyclic m' p q).adjSpectralRadius ≤ (thetaBicyclic m p q).adjSpectralRadius :=
  Nat.le_induction le_rfl (fun k hmk ih ↦ by
    have hk : IsValidThetaParams k p q := by rw [isValidThetaParams_iff] at hval ⊢; omega
    exact le_trans (le_of_lt (adjSpectralRadius_thetaBicyclic_succ_first_lt hk)) ih) m' h

private lemma adjSpectralRadius_thetaBicyclic_lt_first {m m' p q : ℕ}
    (hval : IsValidThetaParams m p q) (h : m < m') :
    (thetaBicyclic m' p q).adjSpectralRadius < (thetaBicyclic m p q).adjSpectralRadius :=
  lt_of_le_of_lt (adjSpectralRadius_thetaBicyclic_le_first hval.succ_first h)
    (adjSpectralRadius_thetaBicyclic_succ_first_lt hval)

/-- Monotonicity of `adjSpectralRadius` on `thetaBicyclic m p q` under lengthening any chain. -/
theorem adjSpectralRadius_thetaBicyclic_le_of_le {m p q m' p' q' : ℕ}
    (hval : IsValidThetaParams m p q) (hm : m ≤ m') (hp : p ≤ p') (hq : q ≤ q') :
    (thetaBicyclic m' p' q').adjSpectralRadius ≤ (thetaBicyclic m p q).adjSpectralRadius := by
  have hv1 : IsValidThetaParams m' p q := by rw [isValidThetaParams_iff] at hval ⊢; omega
  have hv2 : IsValidThetaParams m' p' q := by rw [isValidThetaParams_iff] at hval ⊢; omega
  have h1 := adjSpectralRadius_thetaBicyclic_le_first hval hm
  have h2 := adjSpectralRadius_thetaBicyclic_le_first hv1.swap12 hp
  rw [adjSpectralRadius_thetaBicyclic_swap12 p' m' q,
    adjSpectralRadius_thetaBicyclic_swap12 p m' q] at h2
  have h3 := adjSpectralRadius_thetaBicyclic_le_first hv2.swap13 hq
  rw [adjSpectralRadius_thetaBicyclic_swap13 q' p' m',
    adjSpectralRadius_thetaBicyclic_swap13 q p' m'] at h3
  exact le_trans h3 (le_trans h2 h1)

/-- Strict monotonicity of `adjSpectralRadius` on `thetaBicyclic m p q` under strictly lengthening
at least one chain. -/
theorem adjSpectralRadius_thetaBicyclic_lt_of_le {m p q m' p' q' : ℕ}
    (hval : IsValidThetaParams m p q) (hm : m ≤ m') (hp : p ≤ p') (hq : q ≤ q')
    (hne : (m, p, q) ≠ (m', p', q')) :
    (thetaBicyclic m' p' q').adjSpectralRadius < (thetaBicyclic m p q).adjSpectralRadius := by
  have hv1 : IsValidThetaParams m' p q := by rw [isValidThetaParams_iff] at hval ⊢; omega
  have hv2 : IsValidThetaParams m' p' q := by rw [isValidThetaParams_iff] at hval ⊢; omega
  by_cases hmlt : m < m'
  · exact lt_of_le_of_lt (adjSpectralRadius_thetaBicyclic_le_of_le hv1 le_rfl hp hq)
      (adjSpectralRadius_thetaBicyclic_lt_first hval hmlt)
  · by_cases hplt : p < p'
    · have h2 := adjSpectralRadius_thetaBicyclic_lt_first hv1.swap12 hplt
      rw [adjSpectralRadius_thetaBicyclic_swap12 p' m' q,
        adjSpectralRadius_thetaBicyclic_swap12 p m' q] at h2
      have h1 := adjSpectralRadius_thetaBicyclic_le_first hval hm
      have h3 := adjSpectralRadius_thetaBicyclic_le_of_le hv2 le_rfl le_rfl hq
      exact lt_of_le_of_lt h3 (lt_of_lt_of_le h2 h1)
    · have hqlt : q < q' := by
        rcases eq_or_lt_of_le hq with rfl | hlt
        · exact absurd (by ext <;> dsimp only <;> omega) hne
        · exact hlt
      have h3 := adjSpectralRadius_thetaBicyclic_lt_first hv2.swap13 hqlt
      rw [adjSpectralRadius_thetaBicyclic_swap13 q' p' m',
        adjSpectralRadius_thetaBicyclic_swap13 q p' m'] at h3
      exact lt_of_lt_of_le h3 (adjSpectralRadius_thetaBicyclic_le_of_le hval hm hp le_rfl)

private lemma adjSpectralRadius_dumbbellBicyclic_succ_first_lt {m p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic (m + 1) p q).adjSpectralRadius <
      (dumbbellBicyclic m p q).adjSpectralRadius := by
  classical
  obtain ⟨u, v, c, _, hmem, hc, ⟨e⟩⟩ :=
    exists_subdivideEdge_iso_dumbbellBicyclic_succ_first hm hp hq
  rw [← e.adjSpectralRadius_eq]
  exact adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle_of_connected
    (connected_dumbbellBicyclic hm hp hq) hc hmem rfl

private lemma adjSpectralRadius_dumbbellBicyclic_succ_second_lt {m p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) :
    (dumbbellBicyclic m (p + 1) q).adjSpectralRadius <
      (dumbbellBicyclic m p q).adjSpectralRadius := by
  classical
  obtain ⟨u, v, w, _, hmem, hw, ⟨e⟩⟩ :=
    exists_subdivideEdge_iso_dumbbellBicyclic_succ_second hm hp hq
  rw [← e.adjSpectralRadius_eq]
  exact adjSpectralRadius_subdivideEdge_lt_of_isInternalPath
    (connected_dumbbellBicyclic hm hp hq)
    (two_lt_adjSpectralRadius_dumbbellBicyclic hm hp hq) hw hmem rfl

private lemma adjSpectralRadius_dumbbellBicyclic_le_first {m m' p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (h : m ≤ m') :
    (dumbbellBicyclic m' p q).adjSpectralRadius ≤ (dumbbellBicyclic m p q).adjSpectralRadius :=
  Nat.le_induction le_rfl (fun k hmk ih ↦
    le_trans (le_of_lt (adjSpectralRadius_dumbbellBicyclic_succ_first_lt (by omega) hp hq)) ih) m' h

private lemma adjSpectralRadius_dumbbellBicyclic_lt_first {m m' p q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (h : m < m') :
    (dumbbellBicyclic m' p q).adjSpectralRadius < (dumbbellBicyclic m p q).adjSpectralRadius :=
  lt_of_le_of_lt (adjSpectralRadius_dumbbellBicyclic_le_first (by omega) hp hq h)
    (adjSpectralRadius_dumbbellBicyclic_succ_first_lt hm hp hq)

private lemma adjSpectralRadius_dumbbellBicyclic_le_second {m p p' q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (h : p ≤ p') :
    (dumbbellBicyclic m p' q).adjSpectralRadius ≤ (dumbbellBicyclic m p q).adjSpectralRadius :=
  Nat.le_induction le_rfl (fun k hpk ih ↦
    le_trans (le_of_lt (adjSpectralRadius_dumbbellBicyclic_succ_second_lt hm (by omega) hq)) ih)
    p' h

private lemma adjSpectralRadius_dumbbellBicyclic_lt_second {m p p' q : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (h : p < p') :
    (dumbbellBicyclic m p' q).adjSpectralRadius < (dumbbellBicyclic m p q).adjSpectralRadius :=
  lt_of_le_of_lt (adjSpectralRadius_dumbbellBicyclic_le_second hm (by omega) hq h)
    (adjSpectralRadius_dumbbellBicyclic_succ_second_lt hm hp hq)

/-- Monotonicity of `adjSpectralRadius` on `dumbbellBicyclic m p q` under lengthening any cycle or
bridge. -/
theorem adjSpectralRadius_dumbbellBicyclic_le_of_le {m p q m' p' q' : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (hmm' : m ≤ m') (hpp' : p ≤ p') (hqq' : q ≤ q') :
    (dumbbellBicyclic m' p' q').adjSpectralRadius ≤
      (dumbbellBicyclic m p q).adjSpectralRadius := by
  have h1 := adjSpectralRadius_dumbbellBicyclic_le_first hm hp hq hmm'
  have h2 := adjSpectralRadius_dumbbellBicyclic_le_second (by omega : 3 ≤ m') hp hq hpp'
  have h3 := adjSpectralRadius_dumbbellBicyclic_le_first hq (by omega : 1 ≤ p')
    (by omega : 3 ≤ m') hqq'
  rw [adjSpectralRadius_dumbbellBicyclic_symm q' p' m',
    adjSpectralRadius_dumbbellBicyclic_symm q p' m'] at h3
  exact le_trans h3 (le_trans h2 h1)

/-- Strict monotonicity of `adjSpectralRadius` on `dumbbellBicyclic m p q` under strictly
lengthening at least one cycle or bridge. -/
theorem adjSpectralRadius_dumbbellBicyclic_lt_of_le {m p q m' p' q' : ℕ}
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (hmm' : m ≤ m') (hpp' : p ≤ p') (hqq' : q ≤ q')
    (hne : (m, p, q) ≠ (m', p', q')) :
    (dumbbellBicyclic m' p' q').adjSpectralRadius <
      (dumbbellBicyclic m p q).adjSpectralRadius := by
  by_cases hmlt : m < m'
  · exact lt_of_le_of_lt
      (adjSpectralRadius_dumbbellBicyclic_le_of_le (m := m') (p := p) (q := q)
        (by omega) hp hq le_rfl hpp' hqq')
      (adjSpectralRadius_dumbbellBicyclic_lt_first hm hp hq hmlt)
  · by_cases hplt : p < p'
    · have h1 := adjSpectralRadius_dumbbellBicyclic_le_first hm hp hq hmm'
      have h2 := adjSpectralRadius_dumbbellBicyclic_lt_second (by omega : 3 ≤ m') hp hq hplt
      have h3 := adjSpectralRadius_dumbbellBicyclic_le_of_le (m := m') (p := p') (q := q)
        (by omega) (by omega) hq le_rfl le_rfl hqq'
      exact lt_of_le_of_lt h3 (lt_of_lt_of_le h2 h1)
    · have hqlt : q < q' := by
        rcases eq_or_lt_of_le hqq' with rfl | hlt
        · exact absurd (by ext <;> dsimp only <;> omega) hne
        · exact hlt
      have h3 := adjSpectralRadius_dumbbellBicyclic_lt_first hq (by omega : 1 ≤ p')
        (by omega : 3 ≤ m') hqlt
      rw [adjSpectralRadius_dumbbellBicyclic_symm q' p' m',
        adjSpectralRadius_dumbbellBicyclic_symm q p' m'] at h3
      exact lt_of_lt_of_le h3
        (adjSpectralRadius_dumbbellBicyclic_le_of_le hm hp hq hmm' hpp' le_rfl)

end SubdivisionMonotonicity

end Papers.arxiv_2304_06290
