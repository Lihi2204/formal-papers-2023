/-
Copyright (c) 2026 Lean Formalization Authors. Released under CC0 1.0 Universal.
Source: arXiv:2303.09739v1 (CC0 1.0) — R. C. Díaz, A. I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph",
J. Algebra Appl. (2026), doi:10.1142/s0219498827502483.
-/
module

public import Papers.arxiv_2303_09739.ClusterSpectra

/-!
# Spectral Realizations for Clique-Inserted Cluster Graphs and Join-Clique Unions

This module formalizes the spectral realization theorems for cluster-clique insertions $G(K_{n-k})$
and the join-clique-union family $\mathcal{G}(i) = K_i \vee (K_j \cup K_{n - i - j})$:

1. **Structural isomorphism** (`clusterInsertCliqueIsoJoinCliqueUnion`): for any graph $G$ of order
   $n$ having a $k$-clique $Q$ disjoint from a cluster $(C, S)$ of sizes $|C| = n - k$ and
   $|S| = r \le k$, the clique-inserted graph $G(K_{n-k})$ (`clusterInsertClique G C`) is
   canonically isomorphic to $\mathcal{G}(r) = K_r \vee (K_{n-k} \cup K_{k-r})$
   (`joinCliqueUnionGraph n (n - k) r`).
2. **General join-clique-union spectral realization**
   (`exists_mem_symmPattern_joinCliqueUnionGraph_general` and
   `exists_mem_symmPattern_joinCliqueUnionGraph`): for all $1 \le j \le n - 2$ and
   $1 \le i \le n - j - 1$ (and more generally $1 \le j$ and $0 \le i \le n - j$), any multiset
   $\Lambda$ of $n$ reals with at least $3$ distinct elements and at least two distinct elements of
   multiplicity $\ge 2$ is realized in $\mathcal{S}(\mathcal{G}(i))$.
3. **Cluster-clique insertion spectral realization**
   (`exists_mem_symmPattern_clusterInsertClique` and `exists_mem_symmPattern_clusterInsert_top`):
   under the cluster-clique hypotheses for all $0 \le r \le k$ (including the $r = 1$ cut-vertex
   regime via Jacobi $P_3$ double-clique gluing and the $2 \le r \le k$ regime via consecutive-gap
   complete-graph diagonal avoidance), $\Lambda$ is realized in $\mathcal{S}(G(K_{n-k}))$.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Polynomial
open scoped Matrix

/-! ### Graph Isomorphism Between Clique-Inserted Cluster Graphs and Join-Clique Unions -/

/-- Reindexing a symmetric matrix across a graph isomorphism preserves membership in `symmPattern`
and preserves `symmSpectrum`. -/
theorem mem_symmPattern_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {M : Matrix W W ℝ} (hM : M ∈ H.symmPattern ℝ) :
    M.reindex φ.toEquiv.symm φ.toEquiv.symm ∈ G.symmPattern ℝ ∧
      symmSpectrum (M.reindex φ.toEquiv.symm φ.toEquiv.symm) = symmSpectrum M := by
  rw [H.mem_symmPattern_iff] at hM
  refine ⟨?_, ?_⟩
  · rw [G.mem_symmPattern_iff]
    refine ⟨hM.1.submatrix φ.toEquiv, fun x y hxy ↦ ?_⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [hM.2 (φ.toEquiv x) (φ.toEquiv y) (φ.injective.ne hxy)]
    exact φ.map_rel_iff
  · change (M.reindex φ.toEquiv.symm φ.toEquiv.symm).charpoly.roots = M.charpoly.roots
    rw [Matrix.charpoly_reindex]

/-- Canonical graph isomorphism `clusterInsertClique G C ≃g joinCliqueUnionGraph n (n - k) r`
identifying $C$ with $\mathrm{Fin}\;(n - k)$, $S$ with $\mathrm{Fin}\;r$, and $Q \setminus S$ with
$\mathrm{Fin}\;(n - r - (n - k))$. -/
noncomputable def clusterInsertCliqueIsoJoinCliqueUnion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k r : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = r) (hrk : r ≤ k) :
    clusterInsertClique G C ≃g joinCliqueUnionGraph n (n - k) r := by
  let CF : Finset V := (Set.toFinite C).toFinset
  let SF : Finset V := (Set.toFinite S).toFinset
  have hCF_card : CF.card = n - k := by
    rw [← Set.ncard_eq_toFinset_card C (Set.toFinite C), hC]
  have hSF_card : SF.card = r := by
    rw [← Set.ncard_eq_toFinset_card S (Set.toFinite S), hS]
  have hQ_sub_compl : Q ⊆ CFᶜ := by
    intro x hxQ
    rw [Finset.mem_compl, Set.Finite.mem_toFinset]
    exact Set.disjoint_right.mp hdisj hxQ
  have hnk_eq : (n - k) + k = n := by
    have hle : CF.card + Q.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        intro x hxC hxQ
        exact Finset.mem_compl.mp (hQ_sub_compl hxQ) hxC
    rw [hCF_card, hQ.card_eq, hV] at hle
    omega
  have hCFc_card : CFᶜ.card = k := by
    rw [Finset.card_compl, hV, hCF_card]
    omega
  have hQ_eq : Q = CFᶜ :=
    Finset.eq_of_subset_of_card_le hQ_sub_compl (by rw [hCFc_card, hQ.card_eq])
  have hS_sub_Q : SF ⊆ Q := by
    intro x hxS
    rw [hQ_eq, Finset.mem_compl, Set.Finite.mem_toFinset]
    exact Set.disjoint_right.mp (hCS.disjoint G) ((Set.Finite.mem_toFinset _).mp hxS)
  let RF : Finset V := Q \ SF
  have hRF_card : RF.card = n - r - (n - k) := by
    rw [Finset.card_sdiff_of_subset hS_sub_Q, hQ.card_eq, hSF_card]
    omega
  let eC : {x // x ∈ CF} ≃ Fin (n - k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCF_card])
  let eS : {x // x ∈ SF} ≃ Fin r :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSF_card])
  let eR : {x // x ∈ RF} ≃ Fin (n - r - (n - k)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRF_card])
  let e : V ≃ Fin (n - k) ⊕ Fin r ⊕ Fin (n - r - (n - k)) :=
    { toFun := fun x ↦
        if hxC : x ∈ CF then .inl (eC ⟨x, hxC⟩)
        else if hxS : x ∈ SF then .inr (.inl (eS ⟨x, hxS⟩))
        else .inr (.inr (eR ⟨x, by
          rw [Finset.mem_sdiff, hQ_eq, Finset.mem_compl]
          exact ⟨hxC, hxS⟩⟩))
      invFun := fun y ↦ match y with
        | .inl u => (eC.symm u).1
        | .inr (.inl u) => (eS.symm u).1
        | .inr (.inr u) => (eR.symm u).1
      left_inv := by
        intro x
        by_cases hxC : x ∈ CF
        · simp [hxC]
        · by_cases hxS : x ∈ SF
          · simp [hxC, hxS]
          · simp [hxC, hxS]
      right_inv := by
        rintro (u | (u | u))
        · have hxC : (eC.symm u).1 ∈ CF := (eC.symm u).2
          simp [hxC]
        · have hxS : (eS.symm u).1 ∈ SF := (eS.symm u).2
          have hxC : (eS.symm u).1 ∉ CF := Finset.mem_compl.mp (hQ_sub_compl (hS_sub_Q hxS))
          simp [hxC, hxS]
        · have hxR : (eR.symm u).1 ∈ RF := (eR.symm u).2
          have hxQ : (eR.symm u).1 ∈ Q := (Finset.mem_sdiff.mp hxR).1
          have hxS : (eR.symm u).1 ∉ SF := (Finset.mem_sdiff.mp hxR).2
          have hxC : (eR.symm u).1 ∉ CF := Finset.mem_compl.mp (hQ_sub_compl hxQ)
          simp [hxC, hxS] }
  refine
    { toEquiv := e
      map_rel_iff' := ?_ }
  intro x y
  -- Express x = e.symm ux, y = e.symm uy and case-split on ux, uy
  have hx_eq : x = e.symm (e x) := (e.symm_apply_apply x).symm
  have hy_eq : y = e.symm (e y) := (e.symm_apply_apply y).symm
  generalize e x = ux at hx_eq ⊢
  generalize e y = uy at hy_eq ⊢
  rw [hx_eq, hy_eq, clusterInsertClique_adj]
  have hC_mem : ∀ w, e.symm w ∈ C ↔ ∃ u, w = .inl u := by
    rintro (u | (u | u))
    · simp only [e, Equiv.coe_fn_symm_mk, Sum.inl.injEq, exists_eq', iff_true]
      exact (Set.Finite.mem_toFinset _).mp (eC.symm u).2
    · simp only [e, Equiv.coe_fn_symm_mk, reduceCtorEq, exists_false, iff_false]
      intro hmem
      exact Finset.mem_compl.mp (hQ_sub_compl (hS_sub_Q (eS.symm u).2))
        ((Set.Finite.mem_toFinset _).mpr hmem)
    · simp only [e, Equiv.coe_fn_symm_mk, reduceCtorEq, exists_false, iff_false]
      intro hmem
      have hxQ : (eR.symm u).1 ∈ Q := (Finset.mem_sdiff.mp (eR.symm u).2).1
      exact Finset.mem_compl.mp (hQ_sub_compl hxQ) ((Set.Finite.mem_toFinset _).mpr hmem)
  have hQ_mem : ∀ w, (∀ u, w ≠ .inl u) → e.symm w ∈ Q := by
    rintro (u | (u | u)) hw
    · exact (hw u rfl).elim
    · exact hS_sub_Q (eS.symm u).2
    · exact (Finset.mem_sdiff.mp (eR.symm u).2).1
  rcases ux with u | (u | u) <;> rcases uy with v | (v | v)
  · have hxC : e.symm (.inl u) ∈ C := (hC_mem (.inl u)).mpr ⟨u, rfl⟩
    have hyC : e.symm (.inl v) ∈ C := (hC_mem (.inl v)).mpr ⟨v, rfl⟩
    change u ≠ v ↔ _
    simp only [hxC, hyC, true_and, ne_eq, e.symm.injective.eq_iff, Sum.inl.injEq]
    exact ⟨fun huv ↦ Or.inr huv, fun h ↦ h.elim
      (fun hadj huv ↦ G.loopless.irrefl _ (huv ▸ hadj)) id⟩
  · have hxC : e.symm (.inl u) ∈ C := (hC_mem (.inl u)).mpr ⟨u, rfl⟩
    have hy_notC : e.symm (.inr (.inl v)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hyS : e.symm (.inr (.inl v)) ∈ S :=
      (Set.Finite.mem_toFinset _).mp (eS.symm v).2
    change True ↔ _
    simp only [hy_notC, and_false, false_and, or_false, true_iff]
    rw [← SimpleGraph.mem_neighborSet, hCS.2.2.1 _ hxC]
    exact hyS
  · have hxC : e.symm (.inl u) ∈ C := (hC_mem (.inl u)).mpr ⟨u, rfl⟩
    have hy_notC : e.symm (.inr (.inr v)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hy_notS : e.symm (.inr (.inr v)) ∉ S := fun h ↦
      (Finset.mem_sdiff.mp (eR.symm v).2).2 ((Set.Finite.mem_toFinset _).mpr h)
    change False ↔ _
    simp only [hy_notC, and_false, false_and, or_false, false_iff]
    rw [← SimpleGraph.mem_neighborSet, hCS.2.2.1 _ hxC]
    exact hy_notS
  · have hx_notC : e.symm (.inr (.inl u)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hyC : e.symm (.inl v) ∈ C := (hC_mem (.inl v)).mpr ⟨v, rfl⟩
    have hxS : e.symm (.inr (.inl u)) ∈ S :=
      (Set.Finite.mem_toFinset _).mp (eS.symm u).2
    change True ↔ _
    simp only [hx_notC, false_and, or_false, true_iff]
    rw [G.adj_comm, ← SimpleGraph.mem_neighborSet, hCS.2.2.1 _ hyC]
    exact hxS
  · have hx_notC : e.symm (.inr (.inl u)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hxQ : e.symm (.inr (.inl u)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    have hyQ : e.symm (.inr (.inl v)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    change u ≠ v ↔ _
    simp only [hx_notC, false_and, or_false]
    exact ⟨fun huv ↦ hQ.1 hxQ hyQ (e.symm.injective.ne (fun h ↦ huv (Sum.inl.inj (Sum.inr.inj h)))),
      fun hadj huv ↦ G.loopless.irrefl _ (huv ▸ hadj)⟩
  · have hx_notC : e.symm (.inr (.inl u)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hxQ : e.symm (.inr (.inl u)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    have hyQ : e.symm (.inr (.inr v)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    change True ↔ _
    simp only [hx_notC, false_and, or_false, true_iff]
    exact hQ.1 hxQ hyQ (e.symm.injective.ne (fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)))
  · have hx_notC : e.symm (.inr (.inr u)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hyC : e.symm (.inl v) ∈ C := (hC_mem (.inl v)).mpr ⟨v, rfl⟩
    have hx_notS : e.symm (.inr (.inr u)) ∉ S := fun h ↦
      (Finset.mem_sdiff.mp (eR.symm u).2).2 ((Set.Finite.mem_toFinset _).mpr h)
    change False ↔ _
    simp only [hx_notC, false_and, or_false, false_iff]
    rw [G.adj_comm, ← SimpleGraph.mem_neighborSet, hCS.2.2.1 _ hyC]
    exact hx_notS
  · have hx_notC : e.symm (.inr (.inr u)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hxQ : e.symm (.inr (.inr u)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    have hyQ : e.symm (.inr (.inl v)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    change True ↔ _
    simp only [hx_notC, false_and, or_false, true_iff]
    exact hQ.1 hxQ hyQ (e.symm.injective.ne (fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)))
  · have hx_notC : e.symm (.inr (.inr u)) ∉ C := fun h ↦ by
      rcases (hC_mem _).mp h with ⟨w, hw⟩; cases hw
    have hxQ : e.symm (.inr (.inr u)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    have hyQ : e.symm (.inr (.inr v)) ∈ Q := hQ_mem _ (fun _ ↦ Sum.inr_ne_inl)
    change u ≠ v ↔ _
    simp only [hx_notC, false_and, or_false]
    exact ⟨fun huv ↦ hQ.1 hxQ hyQ (e.symm.injective.ne (fun h ↦ huv (Sum.inr.inj (Sum.inr.inj h)))),
      fun hadj huv ↦ G.loopless.irrefl _ (huv ▸ hadj)⟩

/-! ### Auxiliary Realization Lemmas for Complete Blocks and Join-Clique-Union Regimes -/

private lemma exists_complete_or_one_matrix {m : ℕ} (hm : 1 ≤ m) (Γ : Multiset ℝ)
    (hcard : Γ.card = m) (hdist : 2 ≤ m → 2 ≤ Γ.toFinset.card) :
    ∃ A ∈ (⊤ : SimpleGraph (Fin m)).symmPattern ℝ, symmSpectrum A = Γ := by
  by_cases hm1 : m = 1
  · subst hm1
    rcases Multiset.card_eq_one.mp hcard with ⟨z, rfl⟩
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ z
    refine ⟨A, ?_, ?_⟩
    · rw [SimpleGraph.mem_symmPattern_top_iff]
      exact ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
    · have hchar : A.charpoly = X - C z := by
        rw [Matrix.charpoly, Matrix.det_unique]
        simp [Matrix.charmatrix, A]
      change A.charpoly.roots = {z}
      rw [hchar, Polynomial.roots_X_sub_C]
  · rcases exists_completeGraph_matrix_of_two_distinct Γ hcard (hdist (by omega)) with
      ⟨_, _, A, _, hsp, hpat, _⟩
    exact ⟨A, hpat, hsp⟩

private lemma smigoc_mem_joinCliqueUnionGraph {n j i k : ℕ}
    (hk : i + (n - i - j) = k)
    {A₁ : Matrix (Fin j) (Fin j) ℝ} {b : Fin j → ℝ} {u : Fin k → ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ}
    (hA₁ : A₁ ∈ (⊤ : SimpleGraph (Fin j)).symmPattern ℝ)
    (hb : ∀ x : Fin j, b x ≠ 0)
    (hu : ∀ w : Fin k, u w ≠ 0 ↔ w.1 < i)
    (hB : B ∈ (⊤ : SimpleGraph (Fin k)).symmPattern ℝ) :
    let eR : (Fin i ⊕ Fin (n - i - j)) ≃ Fin k := finSumFinEquiv.trans (finCongr hk)
    let e : (Fin j ⊕ Fin i ⊕ Fin (n - i - j)) ≃ (Fin j ⊕ Fin k) :=
      (Equiv.refl (Fin j)).sumCongr eR
    (smigocBlockMatrix A₁ b u B).reindex e.symm e.symm ∈
      (joinCliqueUnionGraph n j i).symmPattern ℝ := by
  intro eR e
  rw [SimpleGraph.mem_symmPattern_top_iff] at hA₁ hB
  have hC_symm : (smigocBlockMatrix A₁ b u B).IsSymm := by
    refine Matrix.IsSymm.fromBlocks hA₁.1 ?_ hB.1
    ext x w
    simp [mul_comm]
  rw [(joinCliqueUnionGraph n j i).mem_symmPattern_iff]
  refine ⟨hC_symm.submatrix e, fun x y hxy ↦ ?_⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rcases x with u₁ | (u₁ | u₁) <;> rcases y with v₁ | (v₁ | v₁)
  · have huv : u₁ ≠ v₁ := fun h ↦ hxy (congr_arg Sum.inl h)
    change A₁ u₁ v₁ ≠ 0 ↔ u₁ ≠ v₁
    exact ⟨fun _ ↦ huv, fun _ ↦ hA₁.2 u₁ v₁ huv⟩
  · change b u₁ * u (eR (.inl v₁)) ≠ 0 ↔ True
    rw [iff_true, mul_ne_zero_iff]
    refine ⟨hb u₁, (hu _).mpr ?_⟩
    simp [eR, v₁.2]
  · change b u₁ * u (eR (.inr v₁)) ≠ 0 ↔ False
    rw [iff_false, not_not]
    have hu0 : u (eR (.inr v₁)) = 0 := by
      by_contra hne
      have hlt := (hu _).mp hne
      simp only [eR, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd] at hlt
      omega
    rw [hu0, mul_zero]
  · change u (eR (.inl u₁)) * b v₁ ≠ 0 ↔ True
    rw [iff_true, mul_ne_zero_iff]
    refine ⟨(hu _).mpr ?_, hb v₁⟩
    simp [eR, u₁.2]
  · have hne : eR (.inl u₁) ≠ eR (.inl v₁) :=
      eR.injective.ne (fun h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inl) (Sum.inl.inj h)))
    change B (eR (.inl u₁)) (eR (.inl v₁)) ≠ 0 ↔ u₁ ≠ v₁
    exact ⟨fun _ h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inl) h), fun _ ↦ hB.2 _ _ hne⟩
  · have hne : eR (.inl u₁) ≠ eR (.inr v₁) := eR.injective.ne Sum.inl_ne_inr
    change B (eR (.inl u₁)) (eR (.inr v₁)) ≠ 0 ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ hB.2 _ _ hne⟩
  · change u (eR (.inr u₁)) * b v₁ ≠ 0 ↔ False
    rw [iff_false, not_not]
    have hu0 : u (eR (.inr u₁)) = 0 := by
      by_contra hne
      have hlt := (hu _).mp hne
      simp only [eR, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd] at hlt
      omega
    rw [hu0, zero_mul]
  · have hne : eR (.inr u₁) ≠ eR (.inl v₁) := eR.injective.ne Sum.inr_ne_inl
    change B (eR (.inr u₁)) (eR (.inl v₁)) ≠ 0 ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ hB.2 _ _ hne⟩
  · have hne : eR (.inr u₁) ≠ eR (.inr v₁) :=
      eR.injective.ne (fun h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inr) (Sum.inr.inj h)))
    change B (eR (.inr u₁)) (eR (.inr v₁)) ≠ 0 ↔ u₁ ≠ v₁
    exact ⟨fun _ h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inr) h), fun _ ↦ hB.2 _ _ hne⟩

/-- Realization for the $i = 1$ cut-vertex regime $K_1 \vee (K_j \cup K_{n - 1 - j})$ by gluing two
complete-graph blocks at the two endpoints of a $3 \times 3$ Jacobi matrix. -/
private lemma realize_joinCliqueUnion_one {n j : ℕ} (hj : 1 ≤ j) (hjk : j + 2 ≤ n)
    (Λ : Multiset ℝ) (hcard : Λ.card = n)
    {r₁ r₂ t : ℝ} (hr12 : r₁ < r₂) (ht1 : t ≠ r₁) (ht2 : t ≠ r₂)
    (hc1 : 2 ≤ Λ.count r₁) (hc2 : 2 ≤ Λ.count r₂) (ht_mem : t ∈ Λ) :
    ∃ M ∈ (joinCliqueUnionGraph n j 1).symmPattern ℝ, symmSpectrum M = Λ := by
  let k : ℕ := n - j
  have hk2 : 2 ≤ k := by omega
  -- Build α : Fin 3 → ℝ (StrictAnti) from {r₁, r₂, t} together with z₁_rem ≠ z₂_rem in {r₁, r₂}
  -- such that z₂_rem = α 0 or z₂_rem = α 2 (guaranteeing J 2 2 ≠ z₂_rem automatically).
  have htriple : ∃ (α : Fin 3 → ℝ) (z₁ z₂ : ℝ),
      StrictAnti α ∧
      (List.ofFn α : Multiset ℝ) ≤ Λ ∧
      z₁ ≠ z₂ ∧
      z₁ ∈ Λ - (List.ofFn α : Multiset ℝ) ∧
      z₂ ∈ Λ - (List.ofFn α : Multiset ℝ) ∧
      (z₂ = α 0 ∨ z₂ = α 2) := by
    rcases lt_or_gt_of_ne ht2 with htr2 | hr2t
    · let α : Fin 3 → ℝ := ![r₂, max r₁ t, min r₁ t]
      have hα : StrictAnti α := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · simp only [α, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact max_lt hr12 htr2
        · change min r₁ t < r₂
          exact lt_of_le_of_lt (min_le_left _ _) hr12
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · change min r₁ t < max r₁ t
          rcases lt_or_gt_of_ne ht1 with htr1 | hr1t
          · rw [max_eq_left htr1.le, min_eq_right htr1.le]; exact htr1
          · rw [max_eq_right hr1t.le, min_eq_left hr1t.le]; exact hr1t
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
      have hofFn : (List.ofFn α : Multiset ℝ) = r₂ ::ₘ r₁ ::ₘ {t} := by
        have hfn : List.ofFn α = [r₂, max r₁ t, min r₁ t] := rfl
        rw [hfn]
        rcases lt_or_gt_of_ne ht1 with htr1 | hr1t
        · rw [max_eq_left htr1.le, min_eq_right htr1.le]; rfl
        · rw [max_eq_right hr1t.le, min_eq_left hr1t.le]
          exact congr_arg (r₂ ::ₘ ·) (Multiset.cons_swap t r₁ 0)
      have hnodup : (List.ofFn α).Nodup := List.nodup_ofFn.mpr hα.injective
      have hle : (List.ofFn α : Multiset ℝ) ≤ Λ := by
        rw [Multiset.le_iff_count]
        intro z
        by_cases hz : z ∈ (List.ofFn α : Multiset ℝ)
        · have hc_one : Multiset.count z (List.ofFn α : Multiset ℝ) = 1 := by
            rw [Multiset.coe_count]
            exact List.count_eq_one_of_mem hnodup (Multiset.mem_coe.mp hz)
          rw [hc_one]
          rw [hofFn, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · omega
          · omega
          · exact Multiset.count_pos.mpr ht_mem
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
      have hr1_rem : r₁ ∈ Λ - (List.ofFn α : Multiset ℝ) := by
        rw [← Multiset.count_pos, Multiset.count_sub]
        have hc_le : Multiset.count r₁ (List.ofFn α : Multiset ℝ) ≤ 1 := by
          rw [Multiset.coe_count]; exact List.nodup_iff_count_le_one.mp hnodup r₁
        omega
      have hr2_rem : r₂ ∈ Λ - (List.ofFn α : Multiset ℝ) := by
        rw [← Multiset.count_pos, Multiset.count_sub]
        have hc_le : Multiset.count r₂ (List.ofFn α : Multiset ℝ) ≤ 1 := by
          rw [Multiset.coe_count]; exact List.nodup_iff_count_le_one.mp hnodup r₂
        omega
      exact ⟨α, r₁, r₂, hα, hle, hr12.ne, hr1_rem, hr2_rem, Or.inl rfl⟩
    · let α : Fin 3 → ℝ := ![t, r₂, r₁]
      have hα : StrictAnti α := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · exact hr2t
        · exact hr12.trans hr2t
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact hr12
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
      have hofFn : (List.ofFn α : Multiset ℝ) = t ::ₘ r₂ ::ₘ {r₁} := rfl
      have hnodup : (List.ofFn α).Nodup := List.nodup_ofFn.mpr hα.injective
      have hle : (List.ofFn α : Multiset ℝ) ≤ Λ := by
        rw [Multiset.le_iff_count]
        intro z
        by_cases hz : z ∈ (List.ofFn α : Multiset ℝ)
        · have hc_one : Multiset.count z (List.ofFn α : Multiset ℝ) = 1 := by
            rw [Multiset.coe_count]
            exact List.count_eq_one_of_mem hnodup (Multiset.mem_coe.mp hz)
          rw [hc_one]
          rw [hofFn, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Multiset.count_pos.mpr ht_mem
          · omega
          · omega
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
      have hr2_rem : r₂ ∈ Λ - (List.ofFn α : Multiset ℝ) := by
        rw [← Multiset.count_pos, Multiset.count_sub]
        have hc_le : Multiset.count r₂ (List.ofFn α : Multiset ℝ) ≤ 1 := by
          rw [Multiset.coe_count]; exact List.nodup_iff_count_le_one.mp hnodup r₂
        omega
      have hr1_rem : r₁ ∈ Λ - (List.ofFn α : Multiset ℝ) := by
        rw [← Multiset.count_pos, Multiset.count_sub]
        have hc_le : Multiset.count r₁ (List.ofFn α : Multiset ℝ) ≤ 1 := by
          rw [Multiset.coe_count]; exact List.nodup_iff_count_le_one.mp hnodup r₁
        omega
      exact ⟨α, r₂, r₁, hα, hle, hr12.ne', hr2_rem, hr1_rem, Or.inr rfl⟩
  rcases htriple with ⟨α, z₁, z₂, hα, hα_le, hz12, hz₁_R, hz₂_R, hz₂_end⟩
  let R : Multiset ℝ := Λ - (List.ofFn α : Multiset ℝ)
  have hαR : (List.ofFn α : Multiset ℝ) + R = Λ := add_tsub_cancel_of_le hα_le
  have hR_card : R.card = (j - 1) + (k - 2) := by
    have hc := congr_arg Multiset.card hαR
    rw [Multiset.card_add, Multiset.coe_card, List.length_ofFn, hcard] at hc
    omega
  -- Split R into U₁ (card j - 1) + U₂ (card k - 2) with (2 ≤ j → z₁ ∈ U₁) ∧ (3 ≤ k → z₂ ∈ U₂)
  have hsplit_R : ∃ U₁ U₂ : Multiset ℝ,
      U₁ + U₂ = R ∧ U₁.card = j - 1 ∧ U₂.card = k - 2 ∧
      (2 ≤ j → z₁ ∈ U₁) ∧ (3 ≤ k → z₂ ∈ U₂) := by
    by_cases hj1 : j = 1
    · refine ⟨0, R, zero_add R, by simp [hj1], by rw [hR_card]; omega,
        fun h ↦ by omega, fun _ ↦ hz₂_R⟩
    · by_cases hk_eq2 : k = 2
      · refine ⟨R, 0, add_zero R, by rw [hR_card, hk_eq2]; omega, by simp [hk_eq2],
          fun _ ↦ hz₁_R, fun h ↦ by omega⟩
      · have hz₂_er : z₂ ∈ R.erase z₁ := (Multiset.mem_erase_of_ne hz12.symm).mpr hz₂_R
        let R' : Multiset ℝ := (R.erase z₁).erase z₂
        have hR'_eq : z₁ ::ₘ z₂ ::ₘ R' = R := by
          dsimp [R']
          rw [Multiset.cons_erase hz₂_er, Multiset.cons_erase hz₁_R]
        have hR'_card : R'.card = (j - 2) + (k - 3) := by
          have hc := congr_arg Multiset.card hR'_eq
          rw [Multiset.card_cons, Multiset.card_cons, hR_card] at hc
          omega
        let L' : List ℝ := R'.sort (· ≤ ·)
        have hL'_len : L'.length = (j - 2) + (k - 3) := by
          rw [Multiset.length_sort, hR'_card]
        let W₁ : Multiset ℝ := (L'.take (j - 2) : Multiset ℝ)
        let W₂ : Multiset ℝ := (L'.drop (j - 2) : Multiset ℝ)
        have hW_sum : W₁ + W₂ = R' := by
          have happ := congr_arg (fun l : List ℝ ↦ (l : Multiset ℝ))
            (List.take_append_drop (j - 2) L')
          rw [← Multiset.coe_add] at happ
          exact happ.trans (Multiset.sort_eq R' (· ≤ ·))
        refine ⟨z₁ ::ₘ W₁, z₂ ::ₘ W₂, ?_, ?_, ?_,
          fun _ ↦ Multiset.mem_cons_self z₁ W₁,
          fun _ ↦ Multiset.mem_cons_self z₂ W₂⟩
        · calc
            (z₁ ::ₘ W₁) + (z₂ ::ₘ W₂) = z₁ ::ₘ z₂ ::ₘ (W₁ + W₂) := by simp [add_comm]
            _ = R := by rw [hW_sum, hR'_eq]
        · simp [W₁, List.length_take, hL'_len]; omega
        · simp [W₂, List.length_drop, hL'_len]; omega
  rcases hsplit_R with ⟨U₁, U₂, hU₁₂_sum, hU₁_card, hU₂_card, hz₁_U₁, hz₂_U₂⟩
  -- Build J ∈ S(P_3) with symmSpectrum J = ofFn α, J 0 0 ≠ z₁, and J 2 2 ≠ z₂
  have hJ_ex : ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
      IsJacobiMatrix J ∧ symmSpectrum J = (List.ofFn α : Multiset ℝ) ∧
      J 0 0 ≠ z₁ ∧ J 2 2 ≠ z₂ := by
    have hα01 : α 1 < α 0 := hα (by decide)
    have hα12 : α 2 < α 1 := hα (by decide)
    let mu₁ : Fin 2 → ℝ := ![(α 0 + α 1) / 2, (α 1 + α 2) / 2]
    let mu₂ : Fin 2 → ℝ := ![(2 * α 0 + α 1) / 3, (α 1 + α 2) / 2]
    have hint₁ : StrictInterlaces α mu₁ := by
      intro s
      fin_cases s
      · change α 1 < (α 0 + α 1) / 2 ∧ (α 0 + α 1) / 2 < α 0
        constructor <;> linarith
      · change α 2 < (α 1 + α 2) / 2 ∧ (α 1 + α 2) / 2 < α 1
        constructor <;> linarith
    have hint₂ : StrictInterlaces α mu₂ := by
      intro s
      fin_cases s
      · change α 1 < (2 * α 0 + α 1) / 3 ∧ (2 * α 0 + α 1) / 3 < α 0
        constructor <;> linarith
      · change α 2 < (α 1 + α 2) / 2 ∧ (α 1 + α 2) / 2 < α 1
        constructor <;> linarith
    rcases exists_isJacobiMatrix_of_strictInterlaces (k := 2) (by omega) α mu₁ hint₁ with
      ⟨J₁, hJ₁, _, hsp₁, hJ₁_0, hbnd₁_lo, hbnd₁_hi, _⟩
    rcases exists_isJacobiMatrix_of_strictInterlaces (k := 2) (by omega) α mu₂ hint₂ with
      ⟨J₂, hJ₂, _, hsp₂, hJ₂_0, hbnd₂_lo, hbnd₂_hi, _⟩
    have h22_ne : ∀ J : Matrix (Fin 3) (Fin 3) ℝ,
        α 2 < J 2 2 → J 2 2 < α 0 → J 2 2 ≠ z₂ := by
      intro J hlo hhi heq
      rcases hz₂_end with hz0 | hz2 <;> linarith
    by_cases h1 : J₁ 0 0 ≠ z₁
    · exact ⟨J₁, hJ₁, hsp₁, h1, h22_ne J₁ hbnd₁_lo hbnd₁_hi⟩
    · push Not at h1
      refine ⟨J₂, hJ₂, hsp₂, fun h2 ↦ ?_, h22_ne J₂ hbnd₂_lo hbnd₂_hi⟩
      have hsum_eq : (∑ s : Fin 2, mu₁ s) = ∑ s : Fin 2, mu₂ s := by
        have h0a : J₁ 0 0 = (∑ r : Fin 3, α r) - ∑ s : Fin 2, mu₁ s := hJ₁_0
        have h0b : J₂ 0 0 = (∑ r : Fin 3, α r) - ∑ s : Fin 2, mu₂ s := hJ₂_0
        linarith
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum_eq
      change (α 0 + α 1) / 2 + (α 1 + α 2) / 2 =
        (2 * α 0 + α 1) / 3 + (α 1 + α 2) / 2 at hsum_eq
      linarith
  rcases hJ_ex with ⟨J, hJ, hJ_spec, hJ0_ne, hJ2_ne⟩
  rcases exists_clique_gluing_block hj (J 0 0) U₁ hU₁_card
    (fun hj2 ↦ ⟨z₁, hz₁_U₁ hj2, hJ0_ne.symm⟩) with
    ⟨B₁, u₁, hB₁_pat, hu₁_norm, hu₁_eig, hu₁_nz, hB₁_erase⟩
  rcases exists_clique_gluing_block (m := n - 1 - j) (by omega) (J 2 2) U₂
    (by rw [hU₂_card]; omega)
    (fun hm2 ↦ ⟨z₂, hz₂_U₂ (by omega), hJ2_ne.symm⟩) with
    ⟨B₂, u₂, hB₂_pat, hu₂_norm, hu₂_eig, hu₂_nz, hB₂_erase⟩
  rw [SimpleGraph.mem_symmPattern_top_iff] at hB₁_pat hB₂_pat
  -- Step 1: glue (B₁, u₁) at vertex 0 of J (remaining vertices: {1, 2} ≃ Fin 2)
  let M₁_core : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ J a.succ b.succ
  let b₁ : Fin 2 → ℝ := fun a ↦ J a.succ 0
  let C₁ : Matrix (Fin 2 ⊕ Fin j) (Fin 2 ⊕ Fin j) ℝ := smigocBlockMatrix M₁_core b₁ u₁ B₁
  let eJ₁ : (Fin 2 ⊕ Unit) ≃ Fin 3 :=
    { toFun := fun x ↦ match x with | .inl a => a.succ | .inr () => 0
      invFun := fun y ↦ if hy : y.1 = 0 then .inr () else .inl ⟨y.1 - 1, by omega⟩
      left_inv := by
        rintro (a | ⟨⟩)
        · fin_cases a <;> rfl
        · rfl
      right_inv := by
        intro y
        fin_cases y <;> rfl }
  have hfrom₁ : Matrix.fromBlocks M₁_core (Matrix.of fun a (_ : Unit) ↦ b₁ a)
      (Matrix.of fun (_ : Unit) b ↦ b₁ b) (Matrix.of fun _ _ ↦ J 0 0) =
      J.reindex eJ₁.symm eJ₁.symm := by
    ext x y
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · rfl
    · rfl
    · simp [b₁, eJ₁, hJ.1.apply b.succ 0]
    · rfl
  have hC₁_spec : symmSpectrum C₁ = (List.ofFn α : Multiset ℝ) + U₁ := by
    rw [symmSpectrum_smigocBlockMatrix M₁_core b₁ (J 0 0) B₁ u₁ hu₁_norm hu₁_eig, hfrom₁]
    change (J.reindex eJ₁.symm eJ₁.symm).charpoly.roots + _ = _
    rw [Matrix.charpoly_reindex]
    change symmSpectrum J + _ = _
    rw [hJ_spec, hB₁_erase]
  have hC₁_symm : C₁.IsSymm := by
    refine Matrix.IsSymm.fromBlocks ?_ ?_ hB₁_pat.1
    · ext a b
      simp only [M₁_core, Matrix.transpose_apply, Matrix.of_apply]
      exact hJ.1.apply a.succ b.succ
    · ext a w
      simp [mul_comm]
  -- Step 2: glue (B₂, u₂) at vertex `.inl 1` of C₁ (which is vertex 2 of J)
  let M₂_core : Matrix (Fin 1 ⊕ Fin j) (Fin 1 ⊕ Fin j) ℝ :=
    Matrix.of fun x y ↦
      C₁ (match x with | .inl _ => .inl 0 | .inr w => .inr w)
         (match y with | .inl _ => .inl 0 | .inr w => .inr w)
  let b₂ : (Fin 1 ⊕ Fin j) → ℝ := fun x ↦
    C₁ (match x with | .inl _ => .inl 0 | .inr w => .inr w) (.inl 1)
  let C₂ : Matrix ((Fin 1 ⊕ Fin j) ⊕ Fin (n - 1 - j))
      ((Fin 1 ⊕ Fin j) ⊕ Fin (n - 1 - j)) ℝ :=
    smigocBlockMatrix M₂_core b₂ u₂ B₂
  let eC₁ : ((Fin 1 ⊕ Fin j) ⊕ Unit) ≃ (Fin 2 ⊕ Fin j) :=
    { toFun := fun x ↦ match x with
        | .inl (.inl _) => .inl 0
        | .inl (.inr w) => .inr w
        | .inr () => .inl 1
      invFun := fun y ↦ match y with
        | .inl a => if a.1 = 0 then .inl (.inl 0) else .inr ()
        | .inr w => .inl (.inr w)
      left_inv := by
        rintro ((a | w) | ⟨⟩)
        · fin_cases a; rfl
        · rfl
        · rfl
      right_inv := by
        rintro (a | w)
        · fin_cases a <;> rfl
        · rfl }
  have hfrom₂ : Matrix.fromBlocks M₂_core (Matrix.of fun x (_ : Unit) ↦ b₂ x)
      (Matrix.of fun (_ : Unit) y ↦ b₂ y) (Matrix.of fun _ _ ↦ J 2 2) =
      C₁.reindex eC₁.symm eC₁.symm := by
    ext x y
    rcases x with (a | w) | ⟨⟩ <;> rcases y with (b | v) | ⟨⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [b₂, eC₁, hC₁_symm.apply (.inl 0) (.inl 1)]
    · simp [b₂, eC₁, hC₁_symm.apply (.inr v) (.inl 1)]
    · rfl
  have hC₂_spec : symmSpectrum C₂ = Λ := by
    rw [symmSpectrum_smigocBlockMatrix M₂_core b₂ (J 2 2) B₂ u₂ hu₂_norm hu₂_eig, hfrom₂]
    change (C₁.reindex eC₁.symm eC₁.symm).charpoly.roots + _ = Λ
    rw [Matrix.charpoly_reindex]
    change symmSpectrum C₁ + _ = Λ
    rw [hC₁_spec, hB₂_erase, add_assoc, hU₁₂_sum, hαR]
  have hC₂_symm : C₂.IsSymm := by
    refine Matrix.IsSymm.fromBlocks ?_ ?_ hB₂_pat.1
    · ext x y
      simp only [M₂_core, Matrix.transpose_apply, Matrix.of_apply]
      exact hC₁_symm.apply _ _
    · ext x w
      simp [mul_comm]
  let eV : (Fin j ⊕ Fin 1 ⊕ Fin (n - 1 - j)) ≃ ((Fin 1 ⊕ Fin j) ⊕ Fin (n - 1 - j)) :=
    { toFun := fun x ↦ match x with
        | .inl w => .inl (.inr w)
        | .inr (.inl a) => .inl (.inl a)
        | .inr (.inr v) => .inr v
      invFun := fun y ↦ match y with
        | .inl (.inl a) => .inr (.inl a)
        | .inl (.inr w) => .inl w
        | .inr v => .inr (.inr v)
      left_inv := by rintro (w | (a | v)) <;> rfl
      right_inv := by rintro ((a | w) | v) <;> rfl }
  let M : Matrix (Fin j ⊕ Fin 1 ⊕ Fin (n - 1 - j))
      (Fin j ⊕ Fin 1 ⊕ Fin (n - 1 - j)) ℝ :=
    C₂.reindex eV.symm eV.symm
  have hJ10 : J 1 0 ≠ 0 := by
    rw [hJ.1.apply 0 1]
    exact (hJ.2.2 0 (by decide)).ne'
  have hJ12 : J 1 2 ≠ 0 := (hJ.2.2 1 (by decide)).ne'
  have hJ20 : J 2 0 = 0 := hJ.2.1 2 0 (by decide)
  have hM_pat : M ∈ (joinCliqueUnionGraph n j 1).symmPattern ℝ := by
    rw [(joinCliqueUnionGraph n j 1).mem_symmPattern_iff]
    refine ⟨hC₂_symm.submatrix eV, fun x y hxy ↦ ?_⟩
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rcases x with u | (u | u) <;> rcases y with v | (v | v)
    · have huv : u ≠ v := fun h ↦ hxy (congr_arg Sum.inl h)
      change B₁ u v ≠ 0 ↔ u ≠ v
      exact ⟨fun _ ↦ huv, fun _ ↦ hB₁_pat.2 u v huv⟩
    · change u₁ u * J 1 0 ≠ 0 ↔ True
      exact ⟨fun _ ↦ trivial, fun _ ↦ mul_ne_zero (hu₁_nz u) hJ10⟩
    · change (u₁ u * J 2 0) * u₂ v ≠ 0 ↔ False
      rw [hJ20, mul_zero, zero_mul]
      simp
    · change J 1 0 * u₁ v ≠ 0 ↔ True
      exact ⟨fun _ ↦ trivial, fun _ ↦ mul_ne_zero hJ10 (hu₁_nz v)⟩
    · exact (hxy (congr_arg (Sum.inr ∘ Sum.inl) (Subsingleton.elim u v))).elim
    · change J 1 2 * u₂ v ≠ 0 ↔ True
      exact ⟨fun _ ↦ trivial, fun _ ↦ mul_ne_zero hJ12 (hu₂_nz v)⟩
    · change u₂ u * (u₁ v * J 2 0) ≠ 0 ↔ False
      rw [hJ20, mul_zero, mul_zero]
      simp
    · change u₂ u * J 1 2 ≠ 0 ↔ True
      exact ⟨fun _ ↦ trivial, fun _ ↦ mul_ne_zero (hu₂_nz u) hJ12⟩
    · have huv : u ≠ v := fun h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inr) h)
      change B₂ u v ≠ 0 ↔ u ≠ v
      exact ⟨fun _ ↦ huv, fun _ ↦ hB₂_pat.2 u v huv⟩
  refine ⟨M, hM_pat, ?_⟩
  change (C₂.reindex eV.symm eV.symm).charpoly.roots = Λ
  rw [Matrix.charpoly_reindex]
  exact hC₂_spec

/-! ### Main Theorems: Join-Clique-Union and Cluster-Clique Insertion Realizations -/

private lemma extract_mult2_triple {n : ℕ} (Λ : Multiset ℝ) (hcard : Λ.card = n)
    (hdist : 3 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    5 ≤ n ∧ ∃ r₁ r₂ t : ℝ,
      r₁ < r₂ ∧ t ≠ r₁ ∧ t ≠ r₂ ∧ 2 ≤ Λ.count r₁ ∧ 2 ≤ Λ.count r₂ ∧ t ∈ Λ := by
  have hord : ∃ r₁ r₂ t : ℝ,
      r₁ < r₂ ∧ t ≠ r₁ ∧ t ≠ r₂ ∧ 2 ≤ Λ.count r₁ ∧ 2 ≤ Λ.count r₂ ∧ t ∈ Λ := by
    rcases hmult2 with ⟨x, y, hxy, hx2, hy2⟩
    have hex_t : ∃ t ∈ Λ.toFinset, t ≠ x ∧ t ≠ y := by
      have hcard_sdiff : 0 < (Λ.toFinset \ {x, y}).card := by
        have hle : ({x, y} : Finset ℝ).card ≤ 2 := Finset.card_le_two
        have hs := Finset.le_card_sdiff {x, y} Λ.toFinset
        omega
      rcases Finset.card_pos.mp hcard_sdiff with ⟨t, ht⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ht
      push Not at ht
      exact ⟨t, ht.1, ht.2.1, ht.2.2⟩
    rcases hex_t with ⟨t, ht_fin, htx, hty⟩
    have ht_mem : t ∈ Λ := Multiset.mem_toFinset.mp ht_fin
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, t, hlt, htx, hty, hx2, hy2, ht_mem⟩
    · exact ⟨y, x, t, hgt, hty, htx, hy2, hx2, ht_mem⟩
  refine ⟨?_, hord⟩
  rcases hord with ⟨r₁, r₂, t, hr12, ht1, ht2, hc1, hc2, ht_mem⟩
  have hsub : ({r₁, r₂, t} : Finset ℝ) ⊆ Λ.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Multiset.mem_toFinset]
    rcases hz with rfl | rfl | rfl
    · exact Multiset.count_pos.mp (by omega)
    · exact Multiset.count_pos.mp (by omega)
    · exact ht_mem
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun z ↦ Λ.count z) hsub
  rw [Multiset.toFinset_sum_count_eq, hcard] at hsum_le
  rw [Finset.sum_insert (by simp [hr12.ne, ht1.symm]),
    Finset.sum_insert (by simp [ht2.symm]), Finset.sum_singleton] at hsum_le
  have ht_cnt : 1 ≤ Λ.count t := Multiset.count_pos.mpr ht_mem
  omega

/-- Core positive-apex realization (`1 ≤ j`, `1 ≤ i < n - j`) for `joinCliqueUnionGraph n j i`. -/
private lemma realize_joinCliqueUnion_pos {n j i : ℕ}
    (hj : 1 ≤ j) (hi_pos : 1 ≤ i) (hi_lt : i < n - j)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : 3 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    ∃ M ∈ (joinCliqueUnionGraph n j i).symmPattern ℝ, symmSpectrum M = Λ := by
  rcases extract_mult2_triple Λ hcard hdist hmult2 with
    ⟨hn5, r₁, r₂, t, hr12, ht1, ht2, hc1, hc2, ht_mem⟩
  let k : ℕ := n - j
  -- Subcase A: i = 1 (double-clique gluing on P_3)
  by_cases hi1 : i = 1
  · subst hi1
    exact realize_joinCliqueUnion_one hj (by omega) Λ hcard hr12 ht1 ht2 hc1 hc2 ht_mem
  -- Subcase B: 2 ≤ i < k (Šmigoc block construction)
  have hi2 : 2 ≤ i := by omega
  have hk_sum : i + (n - i - j) = k := by omega
  by_cases hj1 : j = 1
  · -- j = 1, 2 ≤ i < k: bordered 2 × 2 matrix avoiding Λ₂.toFinset
    subst hj1
    let α : Fin 2 → ℝ := ![r₂, r₁]
    have hα : StrictAnti α := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · exact hr12
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    have hr2_mem : r₂ ∈ Λ := Multiset.count_pos.mp (by omega)
    have hr1_er : r₁ ∈ Λ.erase r₂ :=
      (Multiset.mem_erase_of_ne hr12.ne).mpr (Multiset.count_pos.mp (by omega))
    let Λ₂ : Multiset ℝ := (Λ.erase r₂).erase r₁
    have hαΛ₂ : (List.ofFn α : Multiset ℝ) + Λ₂ = Λ := by
      have hofFn : (List.ofFn α : Multiset ℝ) = r₂ ::ₘ {r₁} := rfl
      rw [hofFn, Multiset.cons_add, Multiset.singleton_add]
      dsimp [Λ₂]
      rw [Multiset.cons_erase hr1_er, Multiset.cons_erase hr2_mem]
    have hΛ₂_card : Λ₂.card = k - 1 := by
      have hc := congr_arg Multiset.card hαΛ₂
      rw [Multiset.card_add, Multiset.coe_card, List.length_ofFn, hcard] at hc
      omega
    have hΛ₂_dist : 2 ≤ Λ₂.toFinset.card := by
      have hr1_in : r₁ ∈ Λ₂ := by
        dsimp [Λ₂]
        rw [← Multiset.count_pos, Multiset.count_erase_self,
          Multiset.count_erase_of_ne hr12.ne]
        omega
      have hr2_in : r₂ ∈ Λ₂ := by
        dsimp [Λ₂]
        rw [← Multiset.count_pos, Multiset.count_erase_of_ne hr12.ne',
          Multiset.count_erase_self]
        omega
      have hsub : ({r₁, r₂} : Finset ℝ) ⊆ Λ₂.toFinset := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Multiset.mem_toFinset]
        rcases hz with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hr12.ne] at hc
      exact hc
    rcases exists_borderedDiag_avoiding_finset (m := 1) le_rfl α hα Λ₂.toFinset with
      ⟨mu, b, a, _, hb_nz, ha_not_fin, hA_spec⟩
    have ha_not : a ∉ Λ₂ := fun h ↦ ha_not_fin (Multiset.mem_toFinset.mpr h)
    rcases exists_clique_matrix_with_support_eigvec hi2 (by omega : i ≤ k) a Λ₂ hΛ₂_card
      ⟨fun heq ↦ (hi_lt.ne heq).elim, fun _ ↦ ⟨ha_not, hΛ₂_dist⟩⟩ with
      ⟨B, u, hB_pat, hu_norm, hu_eig, hu_supp, hB_erase⟩
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal mu
    have hA₁_top : A₁ ∈ (⊤ : SimpleGraph (Fin 1)).symmPattern ℝ := by
      rw [SimpleGraph.mem_symmPattern_top_iff]
      exact ⟨Matrix.isSymm_diagonal mu, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
    have hM_pat := smigoc_mem_joinCliqueUnionGraph hk_sum hA₁_top hb_nz hu_supp hB_pat
    let eR : (Fin i ⊕ Fin (n - i - 1)) ≃ Fin k := finSumFinEquiv.trans (finCongr hk_sum)
    let e : (Fin 1 ⊕ Fin i ⊕ Fin (n - i - 1)) ≃ (Fin 1 ⊕ Fin k) :=
      (Equiv.refl (Fin 1)).sumCongr eR
    refine ⟨(smigocBlockMatrix A₁ b u B).reindex e.symm e.symm, hM_pat, ?_⟩
    change ((smigocBlockMatrix A₁ b u B).reindex e.symm e.symm).charpoly.roots = Λ
    rw [Matrix.charpoly_reindex]
    change symmSpectrum (smigocBlockMatrix A₁ b u B) = Λ
    rw [symmSpectrum_smigocBlockMatrix A₁ b a B u hu_norm hu_eig]
    have hbord_eq : Matrix.fromBlocks A₁ (Matrix.of fun x (_ : Unit) ↦ b x)
        (Matrix.of fun (_ : Unit) y ↦ b y) (Matrix.of fun _ _ ↦ a) =
        borderedDiagMatrix mu b a := rfl
    rw [hbord_eq, hA_spec, hB_erase, hαΛ₂]
  -- Subcase 4b: 2 ≤ j and 2 ≤ i < k (consecutive-gap complete-graph diagonal construction)
  have hj2 : 2 ≤ j := by omega
  have hk3 : 3 ≤ k := by omega
  have hr1_mem : r₁ ∈ Λ := Multiset.count_pos.mp (by omega)
  have hr2_er : r₂ ∈ Λ.erase r₁ :=
    (Multiset.mem_erase_of_ne hr12.ne').mpr (Multiset.count_pos.mp (by omega))
  let Λ' : Multiset ℝ := (Λ.erase r₁).erase r₂
  have hΛ'_eq : r₁ ::ₘ r₂ ::ₘ Λ' = Λ := by
    dsimp [Λ']
    rw [Multiset.cons_erase hr2_er, Multiset.cons_erase hr1_mem]
  have hΛ'_toFinset : Λ'.toFinset = Λ.toFinset := by
    ext z
    simp only [Multiset.mem_toFinset]
    constructor
    · intro hz
      exact Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hz)
    · intro hz
      by_cases hzr1 : z = r₁
      · subst hzr1
        dsimp [Λ']
        rw [Multiset.mem_erase_of_ne hr12.ne, ← Multiset.count_pos, Multiset.count_erase_self]
        omega
      · by_cases hzr2 : z = r₂
        · subst hzr2
          dsimp [Λ']
          rw [← Multiset.count_pos, Multiset.count_erase_self,
            Multiset.count_erase_of_ne hr12.ne']
          omega
        · dsimp [Λ']
          rw [Multiset.mem_erase_of_ne hzr2, Multiset.mem_erase_of_ne hzr1]
          exact hz
  have hΛ'_dist : 3 ≤ Λ'.toFinset.card := by rw [hΛ'_toFinset]; exact hdist
  have hne1 : Λ'.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  let z_min : ℝ := Λ'.toFinset.min' hne1
  have hz_min_fin : z_min ∈ Λ'.toFinset := Finset.min'_mem _ hne1
  have hne2 : (Λ'.toFinset.erase z_min).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hz_min_fin]
    omega
  let z₂ : ℝ := (Λ'.toFinset.erase z_min).min' hne2
  have hz₂_er_fin : z₂ ∈ Λ'.toFinset.erase z_min := Finset.min'_mem _ hne2
  have hz₂_ne : z₂ ≠ z_min := (Finset.mem_erase.mp hz₂_er_fin).1
  have hz₂_fin : z₂ ∈ Λ'.toFinset := (Finset.mem_erase.mp hz₂_er_fin).2
  have hz_lt : z_min < z₂ := lt_of_le_of_ne (Finset.min'_le _ z₂ hz₂_fin) hz₂_ne.symm
  have hno_gap : ∀ z ∈ Λ, z ∉ Set.Ioo z_min z₂ := by
    intro z hz hIoo
    have hz_in : z ∈ Λ'.toFinset := by
      rw [hΛ'_toFinset, Multiset.mem_toFinset]
      exact hz
    have hz_er : z ∈ Λ'.toFinset.erase z_min :=
      Finset.mem_erase.mpr ⟨hIoo.1.ne', hz_in⟩
    have hge : z₂ ≤ z := Finset.min'_le _ z hz_er
    linarith [hIoo.2]
  have hz₂_mem : z₂ ∈ Λ' := Multiset.mem_toFinset.mp hz₂_fin
  have hzmin_er : z_min ∈ Λ'.erase z₂ :=
    (Multiset.mem_erase_of_ne hz₂_ne.symm).mpr (Multiset.mem_toFinset.mp hz_min_fin)
  let W : Multiset ℝ := (Λ'.erase z₂).erase z_min
  have hW_eq : z₂ ::ₘ z_min ::ₘ W = Λ' := by
    dsimp [W]
    rw [Multiset.cons_erase hzmin_er, Multiset.cons_erase hz₂_mem]
  have hW_card : W.card = (j - 1) + (k - 3) := by
    have hc1' := congr_arg Multiset.card hΛ'_eq
    have hc2' := congr_arg Multiset.card hW_eq
    simp only [Multiset.card_cons, hcard] at hc1' hc2'
    omega
  let LW : List ℝ := W.sort (· ≤ ·)
  have hLW_len : LW.length = (j - 1) + (k - 3) := by rw [Multiset.length_sort, hW_card]
  let W₁ : Multiset ℝ := (LW.take (j - 1) : Multiset ℝ)
  let W₂ : Multiset ℝ := (LW.drop (j - 1) : Multiset ℝ)
  have hW_sum : W₁ + W₂ = W := by
    have happ := congr_arg (fun l : List ℝ ↦ (l : Multiset ℝ))
      (List.take_append_drop (j - 1) LW)
    rw [← Multiset.coe_add] at happ
    exact happ.trans (Multiset.sort_eq W (· ≤ ·))
  let Λ₂ : Multiset ℝ := r₁ ::ₘ r₂ ::ₘ W₂
  have hdecomp : (z₂ ::ₘ z_min ::ₘ W₁) + Λ₂ = Λ := by
    dsimp [Λ₂]
    calc
      (z₂ ::ₘ z_min ::ₘ W₁) + (r₁ ::ₘ r₂ ::ₘ W₂)
          = r₁ ::ₘ r₂ ::ₘ z₂ ::ₘ z_min ::ₘ (W₁ + W₂) := by
            simp [add_comm, Multiset.cons_swap]
      _ = r₁ ::ₘ r₂ ::ₘ Λ' := by rw [hW_sum, hW_eq]
      _ = Λ := hΛ'_eq
  have hW₁_gap : ∀ u ∈ W₁, u ∉ Set.Ioo z_min z₂ := by
    intro u hu
    have hu_Λ : u ∈ Λ := by
      rw [← hdecomp]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hu)))
    exact hno_gap u hu_Λ
  have hW₁_card : W₁.card = (j + 1) - 2 := by
    simp [W₁, List.length_take, hLW_len]
  rcases exists_completeGraph_matrix_first_two_eq (n := j + 1) (by omega) hz_lt W₁ hW₁_card
    hW₁_gap with ⟨d₁, hd0, hd1, hmult₁, hA_top⟩
  let A : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := diazJulioMatrix d₁
  let lastJ : Fin (j + 1) := ⟨j, by omega⟩
  let a : ℝ := A lastJ lastJ
  have ha_eq : a = (1 / ((j + 1 : ℕ) : ℝ)) * (z₂ - z_min) + z_min := by
    have hdiag := diazJulioMatrix_last_diag (n := j + 1) (by omega) d₁
    rw [hd0, hd1] at hdiag
    exact hdiag
  have ha_Ioo : a ∈ Set.Ioo z_min z₂ := by
    rw [ha_eq]
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have ht_pos : 0 < 1 / ((j + 1 : ℕ) : ℝ) := by positivity
    have ht_lt1 : 1 / ((j + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hj_pos]
      exact_mod_cast (by omega : 1 < j + 1)
    exact ⟨by nlinarith, by nlinarith⟩
  have ha_not_Λ₂ : a ∉ Λ₂ := by
    intro ha_in
    have ha_Λ : a ∈ Λ := by
      rw [← hdecomp]
      exact Multiset.mem_add.mpr (Or.inr ha_in)
    exact hno_gap a ha_Λ ha_Ioo
  have hΛ₂_card : Λ₂.card = k - 1 := by
    dsimp [Λ₂]
    simp only [Multiset.card_cons, W₂, Multiset.coe_card, List.length_drop, hLW_len]
    omega
  have hΛ₂_dist : 2 ≤ Λ₂.toFinset.card := by
    have hsub : ({r₁, r₂} : Finset ℝ) ⊆ Λ₂.toFinset := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Multiset.mem_toFinset]
      rcases hz with rfl | rfl <;> simp [Λ₂]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hr12.ne] at hc
    exact hc
  rcases exists_clique_matrix_with_support_eigvec hi2 (by omega : i ≤ k) a Λ₂ hΛ₂_card
    ⟨fun heq ↦ (hi_lt.ne heq).elim, fun _ ↦ ⟨ha_not_Λ₂, hΛ₂_dist⟩⟩ with
    ⟨B, u, hB_pat, hu_norm, hu_eig, hu_supp, hB_erase⟩
  rw [SimpleGraph.mem_symmPattern_top_iff] at hA_top
  let A₁ : Matrix (Fin j) (Fin j) ℝ := Matrix.of fun x y ↦ A x.castSucc y.castSucc
  let b : Fin j → ℝ := fun x ↦ A x.castSucc lastJ
  have hA₁_top : A₁ ∈ (⊤ : SimpleGraph (Fin j)).symmPattern ℝ := by
    rw [SimpleGraph.mem_symmPattern_top_iff]
    refine ⟨?_, fun x y hxy ↦ hA_top.2 x.castSucc y.castSucc (Fin.castSucc_injective j |>.ne hxy)⟩
    ext x y
    simp only [A₁, Matrix.transpose_apply, Matrix.of_apply]
    exact hA_top.1.apply x.castSucc y.castSucc
  have hb_nz : ∀ x : Fin j, b x ≠ 0 := fun x ↦
    hA_top.2 x.castSucc lastJ (by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castSucc, lastJ] at hv
      omega)
  let eA : (Fin j ⊕ Unit) ≃ Fin (j + 1) :=
    { toFun := fun x ↦ match x with | .inl u => u.castSucc | .inr () => lastJ
      invFun := fun y ↦ if hy : y.1 < j then .inl ⟨y.1, hy⟩ else .inr ()
      left_inv := by
        rintro (u | ⟨⟩)
        · simp [u.2]
        · simp [lastJ]
      right_inv := by
        intro y
        by_cases hy : y.1 < j
        · simp only [hy, ↓reduceDIte]
          rfl
        · simp only [hy, ↓reduceDIte]
          exact Fin.ext (by dsimp [lastJ]; omega) }
  have hfromA : Matrix.fromBlocks A₁ (Matrix.of fun x (_ : Unit) ↦ b x)
      (Matrix.of fun (_ : Unit) y ↦ b y) (Matrix.of fun _ _ ↦ a) =
      A.reindex eA.symm eA.symm := by
    ext x y
    rcases x with x₁ | ⟨⟩ <;> rcases y with y₁ | ⟨⟩
    · rfl
    · rfl
    · dsimp [b, eA, A]
      exact hA_top.1.apply lastJ y₁.castSucc
    · rfl
  have hM_pat := smigoc_mem_joinCliqueUnionGraph hk_sum hA₁_top hb_nz hu_supp hB_pat
  let eR : (Fin i ⊕ Fin (n - i - j)) ≃ Fin k := finSumFinEquiv.trans (finCongr hk_sum)
  let e : (Fin j ⊕ Fin i ⊕ Fin (n - i - j)) ≃ (Fin j ⊕ Fin k) :=
    (Equiv.refl (Fin j)).sumCongr eR
  refine ⟨(smigocBlockMatrix A₁ b u B).reindex e.symm e.symm, hM_pat, ?_⟩
  change ((smigocBlockMatrix A₁ b u B).reindex e.symm e.symm).charpoly.roots = Λ
  rw [Matrix.charpoly_reindex]
  change symmSpectrum (smigocBlockMatrix A₁ b u B) = Λ
  rw [symmSpectrum_smigocBlockMatrix A₁ b a B u hu_norm hu_eig, hfromA]
  change (A.reindex eA.symm eA.symm).charpoly.roots + _ = Λ
  rw [Matrix.charpoly_reindex]
  change symmSpectrum A + _ = Λ
  rw [symmSpectrum_diazJulioMatrix, hmult₁, hB_erase, hdecomp]

/-- **Join-Clique-Union Spectral Realization**: let $1 \le j$ and $1 \le i \le n - j - 1$
(which implies $j \le n - 2$), and let $\mathcal{G}(i) = K_i \vee (K_j \cup K_{n - i - j})$
(`joinCliqueUnionGraph n j i`). For any multiset $\Lambda$ of $n$ real numbers with at least $3$
distinct elements, at least two of which have algebraic multiplicity $\ge 2$, there exists a matrix
$M \in \mathcal{S}(\mathcal{G}(i))$ with spectrum $\Lambda$. -/
theorem exists_mem_symmPattern_joinCliqueUnionGraph {n j i : ℕ}
    (hj1 : 1 ≤ j) (hi1 : 1 ≤ i) (hi2 : i ≤ n - j - 1)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : 3 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    ∃ M ∈ (joinCliqueUnionGraph n j i).symmPattern ℝ, symmSpectrum M = Λ := by
  have hnj_pos : 0 < n - j := by
    have hle := le_trans hi1 hi2
    omega
  exact realize_joinCliqueUnion_pos hj1 hi1
    (lt_of_le_of_lt hi2 (Nat.sub_lt hnj_pos Nat.zero_lt_one)) Λ hcard hdist hmult2

/-- **General Join-Clique-Union Spectral Realization**: for any $1 \le j \le n$, any $i \le n - j$,
and any multiset $\Lambda$ of $n$ real numbers with at least $3$ distinct elements, at least two of
which have algebraic multiplicity $\ge 2$, there exists $M \in \mathcal{S}(\mathcal{G}(i))$
(`joinCliqueUnionGraph n j i`) with $\sigma(M) = \Lambda$. -/
theorem exists_mem_symmPattern_joinCliqueUnionGraph_general {n j i : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hij : i ≤ n - j)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : 3 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    ∃ M ∈ (joinCliqueUnionGraph n j i).symmPattern ℝ, symmSpectrum M = Λ := by
  rcases extract_mult2_triple Λ hcard hdist hmult2 with
    ⟨hn5, r₁, r₂, t, hr12, ht1, ht2, hc1, hc2, ht_mem⟩
  -- Case 1: i = n - j (complete graph K_n)
  by_cases hi_top : i = n - j
  · have hrem0 : n - i - j = 0 := by omega
    have hcard_V : Fintype.card (Fin j ⊕ Fin i ⊕ Fin (n - i - j)) = n := by
      simp [Fintype.card_sum]
      omega
    let eTop : (Fin j ⊕ Fin i ⊕ Fin (n - i - j)) ≃ Fin n :=
      Fintype.equivFinOfCardEq hcard_V
    have htop_iso : joinCliqueUnionGraph n j i ≃g (⊤ : SimpleGraph (Fin n)) :=
      { toEquiv := eTop
        map_rel_iff' := by
          intro x y
          simp only [SimpleGraph.top_adj, ne_eq, eTop.injective.eq_iff]
          rcases x with u | (u | u) <;> rcases y with v | (v | v)
          · simp [joinCliqueUnionGraph_adj]
          · simp [joinCliqueUnionGraph_adj]
          · exact Fin.elim0 (hrem0 ▸ v)
          · simp [joinCliqueUnionGraph_adj]
          · simp [joinCliqueUnionGraph_adj]
          · exact Fin.elim0 (hrem0 ▸ v)
          · exact Fin.elim0 (hrem0 ▸ u)
          · exact Fin.elim0 (hrem0 ▸ u)
          · exact Fin.elim0 (hrem0 ▸ u) }
    rcases exists_complete_or_one_matrix (by omega) Λ hcard (fun _ ↦ by omega) with
      ⟨M₀, hM₀, hsp₀⟩
    rcases mem_symmPattern_of_iso htop_iso hM₀ with ⟨hM, hsp⟩
    exact ⟨_, hM, hsp.trans hsp₀⟩
  have hi_lt : i < n - j := lt_of_le_of_ne hij hi_top
  let k : ℕ := n - j
  have hk_pos : 1 ≤ k := by omega
  -- Case 2: i = 0 (disjoint union K_j ⊔ K_k)
  by_cases hi0 : i = 0
  · subst hi0
    have hsplit0 : ∃ Λ₁ Λ₂ : Multiset ℝ,
        Λ₁ + Λ₂ = Λ ∧ Λ₁.card = j ∧ Λ₂.card = k ∧
        (2 ≤ j → 2 ≤ Λ₁.toFinset.card) ∧ (2 ≤ k → 2 ≤ Λ₂.toFinset.card) := by
      by_cases hj1 : j = 1
      · have hr1_mem : r₁ ∈ Λ := Multiset.count_pos.mp (by omega)
        let Λ₂ := Λ.erase r₁
        have hsum : ({r₁} : Multiset ℝ) + Λ₂ = Λ := by
          rw [Multiset.singleton_add, Multiset.cons_erase hr1_mem]
        have hΛ₂_dist : 2 ≤ Λ₂.toFinset.card := by
          have hr1_in : r₁ ∈ Λ₂ := by
            rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
          have hr2_in : r₂ ∈ Λ₂ :=
            (Multiset.mem_erase_of_ne hr12.ne').mpr (Multiset.count_pos.mp (by omega))
          have hsub : ({r₁, r₂} : Finset ℝ) ⊆ Λ₂.toFinset := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Multiset.mem_toFinset]
            rcases hz with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hr12.ne] at hc
          exact hc
        exact ⟨{r₁}, Λ₂, hsum, by simp [hj1],
          by rw [Multiset.card_erase_of_mem hr1_mem, hcard]; dsimp [k]; omega,
          fun h ↦ by omega, fun _ ↦ hΛ₂_dist⟩
      · by_cases hk1 : k = 1
        · have hr1_mem : r₁ ∈ Λ := Multiset.count_pos.mp (by omega)
          let Λ₁ := Λ.erase r₁
          have hsum : Λ₁ + ({r₁} : Multiset ℝ) = Λ := by
            rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hr1_mem]
          have hΛ₁_dist : 2 ≤ Λ₁.toFinset.card := by
            have hr1_in : r₁ ∈ Λ₁ := by
              rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
            have hr2_in : r₂ ∈ Λ₁ :=
              (Multiset.mem_erase_of_ne hr12.ne').mpr (Multiset.count_pos.mp (by omega))
            have hsub : ({r₁, r₂} : Finset ℝ) ⊆ Λ₁.toFinset := by
              intro z hz
              rw [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Multiset.mem_toFinset]
              rcases hz with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hr12.ne] at hc
            exact hc
          exact ⟨Λ₁, {r₁}, hsum,
            by rw [Multiset.card_erase_of_mem hr1_mem, hcard, Nat.pred_eq_sub_one]
               dsimp [k] at hk1; omega,
            by simp [hk1], fun _ ↦ hΛ₁_dist, fun h ↦ by omega⟩
        · have hr1_1 : r₁ ∈ Λ := Multiset.count_pos.mp (by omega)
          have hr1_2 : r₁ ∈ Λ.erase r₁ := by
            rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
          have hr2_1 : r₂ ∈ (Λ.erase r₁).erase r₁ := by
            rw [Multiset.mem_erase_of_ne hr12.ne', Multiset.mem_erase_of_ne hr12.ne']
            exact Multiset.count_pos.mp (by omega)
          have hr2_2 : r₂ ∈ ((Λ.erase r₁).erase r₁).erase r₂ := by
            rw [← Multiset.count_pos, Multiset.count_erase_self,
              Multiset.count_erase_of_ne hr12.ne', Multiset.count_erase_of_ne hr12.ne']
            omega
          let W : Multiset ℝ := (((Λ.erase r₁).erase r₁).erase r₂).erase r₂
          have hW_eq : r₂ ::ₘ r₂ ::ₘ r₁ ::ₘ r₁ ::ₘ W = Λ := by
            dsimp [W]
            have h1 := Multiset.cons_erase hr2_2
            have h2 := Multiset.cons_erase hr2_1
            have h3 := Multiset.cons_erase hr1_2
            have h4 := Multiset.cons_erase hr1_1
            calc
              r₂ ::ₘ r₂ ::ₘ r₁ ::ₘ r₁ ::ₘ W
                  = r₁ ::ₘ r₁ ::ₘ r₂ ::ₘ r₂ ::ₘ W := by
                    simp [Multiset.cons_swap]
              _ = Λ := by rw [h1, h2, h3, h4]
          have hW_card : W.card = (j - 2) + (k - 2) := by
            have hc := congr_arg Multiset.card hW_eq
            simp only [Multiset.card_cons, hcard] at hc
            omega
          let LW : List ℝ := W.sort (· ≤ ·)
          have hLW_len : LW.length = (j - 2) + (k - 2) := by rw [Multiset.length_sort, hW_card]
          let W₁ : Multiset ℝ := (LW.take (j - 2) : Multiset ℝ)
          let W₂ : Multiset ℝ := (LW.drop (j - 2) : Multiset ℝ)
          have hW_sum : W₁ + W₂ = W := by
            have happ := congr_arg (fun l : List ℝ ↦ (l : Multiset ℝ))
              (List.take_append_drop (j - 2) LW)
            rw [← Multiset.coe_add] at happ
            exact happ.trans (Multiset.sort_eq W (· ≤ ·))
          have hpair_dist : ∀ U : Multiset ℝ, 2 ≤ (r₁ ::ₘ r₂ ::ₘ U).toFinset.card := by
            intro U
            have hsub : ({r₁, r₂} : Finset ℝ) ⊆ (r₁ ::ₘ r₂ ::ₘ U).toFinset := by
              intro z hz
              rw [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [Multiset.mem_toFinset]
              rcases hz with rfl | rfl <;> simp
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hr12.ne] at hc
            exact hc
          refine ⟨r₁ ::ₘ r₂ ::ₘ W₁, r₁ ::ₘ r₂ ::ₘ W₂, ?_, ?_, ?_,
            fun _ ↦ hpair_dist W₁, fun _ ↦ hpair_dist W₂⟩
          · calc
              (r₁ ::ₘ r₂ ::ₘ W₁) + (r₁ ::ₘ r₂ ::ₘ W₂)
                  = r₂ ::ₘ r₂ ::ₘ r₁ ::ₘ r₁ ::ₘ (W₁ + W₂) := by
                    simp [add_comm, Multiset.cons_swap]
              _ = Λ := by rw [hW_sum, hW_eq]
          · simp [W₁, List.length_take, hLW_len]; omega
          · simp [W₂, List.length_drop, hLW_len]; omega
    rcases hsplit0 with ⟨Λ₁, Λ₂, hΛ₁₂, hΛ₁_card, hΛ₂_card, hΛ₁_dist, hΛ₂_dist⟩
    rcases exists_complete_or_one_matrix hj Λ₁ hΛ₁_card hΛ₁_dist with ⟨A₁, hA₁, hsp₁⟩
    rcases exists_complete_or_one_matrix hk_pos Λ₂ hΛ₂_card hΛ₂_dist with ⟨B, hB, hsp₂⟩
    rw [SimpleGraph.mem_symmPattern_top_iff] at hA₁ hB
    let M₀ : Matrix (Fin j ⊕ Fin k) (Fin j ⊕ Fin k) ℝ := Matrix.fromBlocks A₁ 0 0 B
    let e0 : (Fin j ⊕ Fin 0 ⊕ Fin (n - 0 - j)) ≃ (Fin j ⊕ Fin k) :=
      { toFun := fun x ↦ match x with
          | .inl u => .inl u
          | .inr (.inl emp) => Fin.elim0 emp
          | .inr (.inr v) => .inr ⟨v.1, by omega⟩
        invFun := fun y ↦ match y with
          | .inl u => .inl u
          | .inr v => .inr (.inr ⟨v.1, by omega⟩)
        left_inv := by
          rintro (u | (emp | v))
          · rfl
          · exact Fin.elim0 emp
          · rfl
        right_inv := by rintro (u | v) <;> rfl }
    let M := M₀.reindex e0.symm e0.symm
    have hM_pat : M ∈ (joinCliqueUnionGraph n j 0).symmPattern ℝ := by
      rw [(joinCliqueUnionGraph n j 0).mem_symmPattern_iff]
      have hM₀_symm : M₀.IsSymm := Matrix.IsSymm.fromBlocks hA₁.1 rfl hB.1
      refine ⟨hM₀_symm.submatrix e0, fun x y hxy ↦ ?_⟩
      simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      rcases x with u | (emp | u) <;> rcases y with v | (emp2 | v)
      · have huv : u ≠ v := fun h ↦ hxy (congr_arg Sum.inl h)
        exact ⟨fun _ ↦ huv, fun _ ↦ hA₁.2 u v huv⟩
      · exact Fin.elim0 emp2
      · simp [M₀, e0, joinCliqueUnionGraph_adj]
      · exact Fin.elim0 emp
      · exact Fin.elim0 emp
      · exact Fin.elim0 emp
      · simp [M₀, e0, joinCliqueUnionGraph_adj]
      · exact Fin.elim0 emp2
      · have huv : u ≠ v := fun h ↦ hxy (congr_arg (Sum.inr ∘ Sum.inr) h)
        have huv' : (⟨u.1, by omega⟩ : Fin k) ≠ ⟨v.1, by omega⟩ :=
          fun h ↦ huv (Fin.ext (Fin.mk.inj h))
        exact ⟨fun _ ↦ huv, fun _ ↦ hB.2 _ _ huv'⟩
    refine ⟨M, hM_pat, ?_⟩
    change (M₀.reindex e0.symm e0.symm).charpoly.roots = Λ
    rw [Matrix.charpoly_reindex]
    have hchar : M₀.charpoly = A₁.charpoly * B.charpoly :=
      Matrix.charpoly_fromBlocks_zero₁₂ A₁ 0 B
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero A₁.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]
    exact (congr_arg₂ (· + ·) hsp₁ hsp₂).trans hΛ₁₂
  exact realize_joinCliqueUnion_pos hj (Nat.pos_of_ne_zero hi0) hi_lt Λ hcard hdist hmult2

/-- **Cluster-Clique Insertion Spectral Realization**: let $G$ be a simple graph of order $n$ having
a clique $Q$ of order $k$ disjoint from a cluster $(C, S)$ of sizes $|C| = n - k$ and
$|S| = r \le k$. For any multiset $\Lambda$ of $n$ real numbers with at least $3$ distinct elements,
at least two of which have algebraic multiplicity $\ge 2$, there exists a matrix
$M \in \mathcal{S}(G(K_{n-k}))$ (`clusterInsertClique G C`) with spectrum $\Lambda$. -/
theorem exists_mem_symmPattern_clusterInsertClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k r : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = r) (hrk : r ≤ k)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : 3 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    ∃ M ∈ (clusterInsertClique G C).symmPattern ℝ, symmSpectrum M = Λ := by
  have hj1 : 1 ≤ n - k := by
    have := hCS.2.1
    omega
  have hr_le : r ≤ n - (n - k) := by
    have hCF_le : (Set.toFinite C).toFinset.card + Q.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        intro z hzC hzQ
        exact Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hzC) hzQ
    rw [← Set.ncard_eq_toFinset_card C (Set.toFinite C), hC, hQ.card_eq, hV] at hCF_le
    omega
  rcases exists_mem_symmPattern_joinCliqueUnionGraph_general hj1 (by omega) hr_le Λ hcard hdist
    hmult2 with ⟨M₀, hM₀, hsp₀⟩
  let φ := clusterInsertCliqueIsoJoinCliqueUnion hV hCS hQ hdisj hC hS hrk
  rcases mem_symmPattern_of_iso φ hM₀ with ⟨hM, hsp⟩
  exact ⟨_, hM, hsp.trans hsp₀⟩

/-- `clusterInsert` formulation of cluster-clique insertion realization for any vertex bijection
$e : C \simeq \mathrm{Fin}\;(n - k)$. -/
theorem exists_mem_symmPattern_clusterInsert_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k r : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = r) (hrk : r ≤ k)
    (e : C ≃ Fin (n - k))
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : 3 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    ∃ M ∈ (clusterInsert G C (⊤ : SimpleGraph (Fin (n - k))) e).symmPattern ℝ,
      symmSpectrum M = Λ := by
  rw [clusterInsert_top_eq_clusterInsertClique]
  exact exists_mem_symmPattern_clusterInsertClique hV hCS hQ hdisj hC hS hrk Λ hcard hdist hmult2

end Papers.arxiv_2303_09739

end
