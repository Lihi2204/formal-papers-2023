/-
Copyright (c) 2026 Lean Formalization Authors. Released under CC0 1.0 Universal.
Source: arXiv:2303.09739v1 (CC0 1.0) — R. C. Díaz, A. I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph",
J. Algebra Appl. (2026), doi:10.1142/s0219498827502483.
-/
module

public import Papers.arxiv_2303_09739.BarbellGraphs

/-!
# Cluster Spectral Realizations and Edge-Deleted Complete Graphs

This module formalizes Theorem 3.2, Remark 3.1, and Corollary 3.1 of Section 3
(`main.tex:551-586`), together with the exact $r = 1$ boundary analysis:

1. **Cluster-clique spectral realization** (`exists_mem_symmPattern_of_clique_cluster`,
   Theorem 3.2, `main.tex:551`): for a simple graph $G$ of order $n$ having a clique $Q$ of order
   $k$ disjoint from a cluster $(C, S)$ of sizes $|C| = n - k$ and $|S| = r$ with $2 \le r \le k$,
   any multiset $\Lambda$ of $n$ reals with at least $n - k + 1$ distinct elements and at least two
   distinct elements of multiplicity $\ge 2$ is realized in $\mathcal{S}(G)$.
2. **Surplus distinct eigenvalues & star specialization**
   (`exists_mem_symmPattern_of_clique_cluster_gt`,
   `exists_mem_symmPattern_of_clique_full_cluster`, Remark 3.1, `main.tex:573-578`): when
   $\Lambda$ has strictly more than $n - k + 1$ distinct elements (or when $r = k \ge 2$), the
   multiplicity-$\ge 2$ hypothesis is unnecessary.
3. **$r = 1$ obstruction** (`not_exists_mem_symmPattern_clique_cluster_r_eq_one`): for $r = 1$,
   the five-vertex graph on `Fin 5` with $C = \{0, 1\}$, $Q = \{2, 3, 4\}$ ($K_3$), $S = \{2\}$,
   and $\Lambda = \{0, 0, 1, 2, 2\}$ satisfies every literal hypothesis at $r = 1$ yet admits no
   realizing matrix in $\mathcal{S}(G)$.
4. **Single-edge-deleted complete graph** (`exists_mem_symmPattern_deleteSingleEdge_of_three_le`
   and `mem_symmPattern_deleteSingleEdge_card_three_iff`, Corollary 3.1, `main.tex:581`): on
   $G = K_n - \{e\}$, every $n$-element real multiset with at least $3$ distinct elements is
   realized in $\mathcal{S}(G)$, and for $n = 3$ a multiset of size $3$ is realized if and only if
   all $3$ elements are distinct.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Polynomial
open scoped Matrix

/-! ### Partition Bijection and Prescribed-Support Clique Eigenvector Infrastructure -/

/-- Partition equivalence `V ≃ Fin m ⊕ Fin k` associated to a cluster $(C, S)$ of sizes
$|C| = m$, $|S| = r \le k$ and a disjoint $k$-clique $Q$ in a graph $G$ of order $m + k$, sending
$C \leftrightarrow \mathrm{Fin}\;m$, $S \leftrightarrow \{w : \mathrm{Fin}\;k \mid w < r\}$, and
$Q \setminus S \leftrightarrow \{w : \mathrm{Fin}\;k \mid r \le w\}$. -/
noncomputable def clusterCliqueEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {m k r : ℕ}
    (hV : Fintype.card V = m + k) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = m) (hS : S.ncard = r) (hrk : r ≤ k) :
    V ≃ (Fin m ⊕ Fin k) := by
  let CF : Finset V := (Set.toFinite C).toFinset
  let SF : Finset V := (Set.toFinite S).toFinset
  have hCF_card : CF.card = m := by
    rw [← Set.ncard_eq_toFinset_card C (Set.toFinite C), hC]
  have hSF_card : SF.card = r := by
    rw [← Set.ncard_eq_toFinset_card S (Set.toFinite S), hS]
  have hQF_card : Q.card = k := hQ.card_eq
  have hQ_sub_compl : Q ⊆ CFᶜ := by
    intro x hxQ
    rw [Finset.mem_compl, Set.Finite.mem_toFinset]
    exact Set.disjoint_right.mp hdisj hxQ
  have hCFc_card : CFᶜ.card = k := by
    rw [Finset.card_compl, hV, hCF_card]
    omega
  have hQ_eq : Q = CFᶜ :=
    Finset.eq_of_subset_of_card_le hQ_sub_compl (by omega)
  have hS_sub_Q : SF ⊆ Q := by
    intro x hxS
    rw [hQ_eq, Finset.mem_compl, Set.Finite.mem_toFinset]
    exact Set.disjoint_right.mp (hCS.disjoint G) ((Set.Finite.mem_toFinset _).mp hxS)
  let RF : Finset V := Q \ SF
  have hRF_card : RF.card = k - r := by
    rw [Finset.card_sdiff_of_subset hS_sub_Q, hQF_card, hSF_card]
  let eC : {x // x ∈ CF} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCF_card])
  let eS : {x // x ∈ SF} ≃ Fin r :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSF_card])
  let eR : {x // x ∈ RF} ≃ Fin (k - r) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRF_card])
  exact
    { toFun := fun x ↦
        if hxC : x ∈ CF then .inl (eC ⟨x, hxC⟩)
        else if hxS : x ∈ SF then .inr ⟨(eS ⟨x, hxS⟩).1, by omega⟩
        else .inr ⟨r + (eR ⟨x, by
          rw [Finset.mem_sdiff, hQ_eq, Finset.mem_compl]
          exact ⟨hxC, hxS⟩⟩).1, by
          have := (eR ⟨x, by
            rw [Finset.mem_sdiff, hQ_eq, Finset.mem_compl]
            exact ⟨hxC, hxS⟩⟩).2
          omega⟩
      invFun := fun y ↦ match y with
        | .inl i => (eC.symm i).1
        | .inr w =>
          if hw : w.1 < r then (eS.symm ⟨w.1, hw⟩).1
          else (eR.symm ⟨w.1 - r, by omega⟩).1
      left_inv := by
        intro x
        by_cases hxC : x ∈ CF
        · simp [hxC]
        · by_cases hxS : x ∈ SF
          · simp [hxC, hxS]
          · have hlt : ¬(r + (eR ⟨x, by
              rw [Finset.mem_sdiff, hQ_eq, Finset.mem_compl]
              exact ⟨hxC, hxS⟩⟩).1 < r) := by omega
            simp only [hxC, hxS, ↓reduceDIte, hlt]
            have hsub : (⟨r + (eR ⟨x, by
                rw [Finset.mem_sdiff, hQ_eq, Finset.mem_compl]
                exact ⟨hxC, hxS⟩⟩).1 - r, by omega⟩ : Fin (k - r)) =
              eR ⟨x, by
                rw [Finset.mem_sdiff, hQ_eq, Finset.mem_compl]
                exact ⟨hxC, hxS⟩⟩ := Fin.ext (by dsimp; omega)
            rw [hsub]
            simp
      right_inv := by
        rintro (i | w)
        · have hxC : (eC.symm i).1 ∈ CF := (eC.symm i).2
          simp [hxC]
        · by_cases hw : w.1 < r
          · have hxS : (eS.symm ⟨w.1, hw⟩).1 ∈ SF := (eS.symm ⟨w.1, hw⟩).2
            have hxC : (eS.symm ⟨w.1, hw⟩).1 ∉ CF :=
              Finset.mem_compl.mp (hQ_sub_compl (hS_sub_Q hxS))
            simp only [hw, hxC, hxS, ↓reduceDIte]
            refine congr_arg Sum.inr (Fin.ext ?_)
            dsimp
            exact congr_arg Fin.val (eS.apply_symm_apply ⟨w.1, hw⟩)
          · have hxR : (eR.symm ⟨w.1 - r, by omega⟩).1 ∈ RF :=
              (eR.symm ⟨w.1 - r, by omega⟩).2
            have hxQ : (eR.symm ⟨w.1 - r, by omega⟩).1 ∈ Q := (Finset.mem_sdiff.mp hxR).1
            have hxS : (eR.symm ⟨w.1 - r, by omega⟩).1 ∉ SF := (Finset.mem_sdiff.mp hxR).2
            have hxC : (eR.symm ⟨w.1 - r, by omega⟩).1 ∉ CF :=
              Finset.mem_compl.mp (hQ_sub_compl hxQ)
            simp only [hw, hxC, hxS, ↓reduceDIte]
            refine congr_arg Sum.inr (Fin.ext ?_)
            dsimp
            have hval := congr_arg Fin.val (eR.apply_symm_apply ⟨w.1 - r, by omega⟩)
            dsimp at hval
            rw [hval]
            omega }

/-- Characterization of the vertex partition induced by `clusterCliqueEquiv`. -/
theorem clusterCliqueEquiv_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {m k r : ℕ}
    (hV : Fintype.card V = m + k) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = m) (hS : S.ncard = r) (hrk : r ≤ k) :
    let e := clusterCliqueEquiv hV hCS hQ hdisj hC hS hrk
    (∀ x : V, (∃ i : Fin m, e x = .inl i) ↔ x ∈ C) ∧
    (∀ (x : V) (w : Fin k), e x = .inr w → x ∈ Q ∧ (w.1 < r ↔ x ∈ S)) := by
  intro e
  let CF : Finset V := (Set.toFinite C).toFinset
  let SF : Finset V := (Set.toFinite S).toFinset
  have hCF_card : CF.card = m := by rw [← Set.ncard_eq_toFinset_card C (Set.toFinite C), hC]
  have hQ_sub_compl : Q ⊆ CFᶜ := fun x hxQ ↦ by
    rw [Finset.mem_compl, Set.Finite.mem_toFinset]
    exact Set.disjoint_right.mp hdisj hxQ
  have hQ_eq : Q = CFᶜ := Finset.eq_of_subset_of_card_le hQ_sub_compl (by
    rw [Finset.card_compl, hV, hCF_card, hQ.card_eq]
    omega)
  constructor
  · intro x
    by_cases hxC : x ∈ C
    · simp [e, clusterCliqueEquiv, hxC]
    · by_cases hxS : x ∈ S <;> simp [e, clusterCliqueEquiv, hxC, hxS]
  · intro x w hew
    dsimp [e, clusterCliqueEquiv] at hew
    by_cases hxC : x ∈ (Set.toFinite C).toFinset
    · simp [hxC] at hew
    · have hxQ : x ∈ Q := by
        rw [hQ_eq, Finset.mem_compl]
        exact hxC
      refine ⟨hxQ, ?_⟩
      by_cases hxS : x ∈ (Set.toFinite S).toFinset
      · simp only [hxC, hxS, ↓reduceDIte, Sum.inr.injEq] at hew
        rw [← hew]
        simp only [(Set.Finite.mem_toFinset _).mp hxS, iff_true]
        exact Fin.is_lt _
      · simp only [hxC, hxS, ↓reduceDIte, Sum.inr.injEq] at hew
        rw [← hew]
        have hxS' : x ∉ S := fun h ↦ hxS ((Set.Finite.mem_toFinset _).mpr h)
        simp only [hxS', iff_false]
        omega

/-- Constructs a complete-graph matrix $B \in \mathcal{S}(K_k)$ with unit eigenvector $u$ for
eigenvalue $a$ whose nonzero support is `{w : Fin k | w.1 < r}` (`2 ≤ r ≤ k`). -/
theorem exists_clique_matrix_with_support_eigvec {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (a : ℝ) (Λ₂ : Multiset ℝ) (hcard : Λ₂.card = k - 1)
    (hcond : (r = k → ∃ z ∈ Λ₂, z ≠ a) ∧
      (r < k → a ∉ Λ₂ ∧ 2 ≤ Λ₂.toFinset.card)) :
    ∃ (B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ),
      B ∈ (⊤ : SimpleGraph (Fin k)).symmPattern ℝ ∧
      u ⬝ᵥ u = 1 ∧
      B *ᵥ u = a • u ∧
      (∀ w : Fin k, u w ≠ 0 ↔ w.1 < r) ∧
      (symmSpectrum B).erase a = Λ₂ := by
  by_cases hr_eq : r = k
  · subst hr_eq
    rcases exists_clique_gluing_block (m := r) (by omega) a Λ₂ hcard (fun _ ↦ hcond.1 rfl) with
      ⟨B, u, hB, hu_norm, hu_eig, hu_nz, herase⟩
    exact ⟨B, u, hB, hu_norm, hu_eig, fun w ↦ ⟨fun _ ↦ w.2, fun _ ↦ hu_nz w⟩, herase⟩
  · have hr_lt : r < k := by omega
    have hk3 : 3 ≤ k := by omega
    rcases hcond.2 hr_lt with ⟨ha_not, hΛ₂_dist⟩
    let Γ : Multiset ℝ := a ::ₘ Λ₂
    have hΓ_card : Γ.card = k := by
      rw [Multiset.card_cons, hcard]
      omega
    have hΓ_count : Γ.count a = 1 := by
      rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha_not]
    have hΓ_dist : 3 ≤ Γ.toFinset.card := by
      have hto : Γ.toFinset = insert a Λ₂.toFinset := Multiset.toFinset_cons a Λ₂
      have ha_not_fin : a ∉ Λ₂.toFinset := fun h ↦ ha_not (Multiset.mem_toFinset.mp h)
      rw [hto, Finset.card_insert_of_notMem ha_not_fin]
      omega
    let pos : Fin k := ⟨k - r + 1, by omega⟩
    rcases exists_completeGraph_matrix_pos_eq hk3 Γ hΓ_card hΓ_dist hΓ_count pos
      (by dsimp [pos]; omega) with ⟨d, hd_pos, hmult, hB_pat⟩
    let B : Matrix (Fin k) (Fin k) ℝ := diazJulioMatrix d
    let v : Fin k → ℝ := diazJulioEigvec k pos
    let nsq : ℝ := diazJulioNormSq k pos
    have hnsq_pos : 0 < nsq := diazJulioNormSq_pos pos
    have hsqrt_pos : 0 < Real.sqrt nsq := Real.sqrt_pos.mpr hnsq_pos
    let s : ℝ := (Real.sqrt nsq)⁻¹
    let u : Fin k → ℝ := s • v
    refine ⟨B, u, hB_pat, ?_, ?_, ?_, ?_⟩
    · change (s • v) ⬝ᵥ (s • v) = 1
      rw [smul_dotProduct, dotProduct_smul, dotProduct_diazJulioEigvec_self, smul_eq_mul,
        smul_eq_mul]
      change s * (s * nsq) = 1
      dsimp [s]
      field_simp [hsqrt_pos.ne', hnsq_pos.ne']
      exact (Real.sq_sqrt hnsq_pos.le).symm
    · dsimp [u, B]
      rw [Matrix.mulVec_smul, diazJulioMatrix_mulVec_eigvec, hd_pos, smul_comm]
    · intro w
      change s * v w ≠ 0 ↔ w.1 < r
      rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero hsqrt_pos.ne'),
        diazJulioEigvec_ne_zero_iff]
      dsimp [pos]
      omega
    · rw [symmSpectrum_diazJulioMatrix, hmult, Multiset.erase_cons_head]

/-- Glues a left block $A_1$ (`Fin m × Fin m`) and a right clique block $B$ (`Fin k × Fin k`)
along `clusterCliqueEquiv` into either $\mathcal{S}(G)$ (when $A_1$ is diagonal) or
$\mathcal{S}(G(K_m))$ (when $A_1 \in \mathcal{S}(K_m)$). -/
theorem smigoc_mem_cluster_symmPattern {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {m k r : ℕ}
    (hV : Fintype.card V = m + k) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = m) (hS : S.ncard = r) (hrk : r ≤ k)
    {A₁ : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} {u : Fin k → ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ}
    (hb : ∀ i : Fin m, b i ≠ 0)
    (hu : ∀ w : Fin k, u w ≠ 0 ↔ w.1 < r)
    (hB : B ∈ (⊤ : SimpleGraph (Fin k)).symmPattern ℝ) :
    let e := clusterCliqueEquiv hV hCS hQ hdisj hC hS hrk
    let M : Matrix V V ℝ := (smigocBlockMatrix A₁ b u B).reindex e.symm e.symm
    (A₁.IsSymm ∧ (∀ i j : Fin m, i ≠ j → A₁ i j = 0) → M ∈ G.symmPattern ℝ) ∧
    (A₁ ∈ (⊤ : SimpleGraph (Fin m)).symmPattern ℝ →
      M ∈ (clusterInsertClique G C).symmPattern ℝ) := by
  intro e M
  rcases clusterCliqueEquiv_spec hV hCS hQ hdisj hC hS hrk with ⟨he_inl, he_inr⟩
  rw [SimpleGraph.mem_symmPattern_top_iff] at hB
  have hcross : ∀ (x y : V) (i : Fin m) (w : Fin k),
      e x = .inl i → e y = .inr w → (b i * u w ≠ 0 ↔ G.Adj x y) := by
    intro x y i w hxi hyw
    have hxC : x ∈ C := (he_inl x).mp ⟨i, hxi⟩
    rcases he_inr y w hyw with ⟨_, hwS⟩
    rw [mul_ne_zero_iff, and_iff_right (hb i), hu w, hwS, ← hCS.2.2.1 x hxC,
      SimpleGraph.mem_neighborSet]
  have hcliq_adj : ∀ (x y : V) (w₁ w₂ : Fin k),
      x ≠ y → e x = .inr w₁ → e y = .inr w₂ → (B w₁ w₂ ≠ 0 ↔ G.Adj x y) := by
    intro x y w₁ w₂ hxy hw1 hw2
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hxy (e.injective (hw1.trans (h ▸ hw2.symm)))
    have hxQ : x ∈ Q := (he_inr x w₁ hw1).1
    have hyQ : y ∈ Q := (he_inr y w₂ hw2).1
    exact ⟨fun _ ↦ hQ.1 hxQ hyQ hxy, fun _ ↦ hB.2 w₁ w₂ hw_ne⟩
  constructor
  · rintro ⟨hA₁_symm, hA₁_diag⟩
    have hC_symm : (smigocBlockMatrix A₁ b u B).IsSymm := by
      refine Matrix.IsSymm.fromBlocks hA₁_symm ?_ hB.1
      ext i w
      simp [mul_comm]
    rw [G.mem_symmPattern_iff]
    refine ⟨hC_symm.submatrix e, fun x y hxy ↦ ?_⟩
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rcases hx : e x with i | w₁ <;> rcases hy : e y with j | w₂
    · have hij : i ≠ j := fun h ↦ hxy (e.injective (hx.trans (h ▸ hy.symm)))
      have hxC : x ∈ C := (he_inl x).mp ⟨i, hx⟩
      have hyC : y ∈ C := (he_inl y).mp ⟨j, hy⟩
      have hnadj : ¬G.Adj x y := hCS.1 hxC hyC hxy
      simp [smigocBlockMatrix_def, hA₁_diag i j hij, hnadj]
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      exact hcross x y i w₂ hx hy
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      rw [mul_comm, hcross y x j w₁ hy hx]
      exact G.adj_comm y x
    · simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂]
      exact hcliq_adj x y w₁ w₂ hxy hx hy
  · intro hA₁_top
    rw [SimpleGraph.mem_symmPattern_top_iff] at hA₁_top
    have hC_symm : (smigocBlockMatrix A₁ b u B).IsSymm := by
      refine Matrix.IsSymm.fromBlocks hA₁_top.1 ?_ hB.1
      ext i w
      simp [mul_comm]
    rw [(clusterInsertClique G C).mem_symmPattern_iff]
    refine ⟨hC_symm.submatrix e, fun x y hxy ↦ ?_⟩
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      clusterInsertClique_adj]
    rcases hx : e x with i | w₁ <;> rcases hy : e y with j | w₂
    · have hij : i ≠ j := fun h ↦ hxy (e.injective (hx.trans (h ▸ hy.symm)))
      have hxC : x ∈ C := (he_inl x).mp ⟨i, hx⟩
      have hyC : y ∈ C := (he_inl y).mp ⟨j, hy⟩
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₁]
      exact ⟨fun _ ↦ Or.inr ⟨hxC, hyC, hxy⟩, fun _ ↦ hA₁_top.2 i j hij⟩
    · have hy_notC : y ∉ C := fun hyC ↦ by
        rcases (he_inl y).mpr hyC with ⟨j, hj⟩
        rw [hy] at hj
        cases hj
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hy_notC,
        false_and, and_false, or_false]
      exact hcross x y i w₂ hx hy
    · have hx_notC : x ∉ C := fun hxC ↦ by
        rcases (he_inl x).mpr hxC with ⟨i, hi⟩
        rw [hx] at hi
        cases hi
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hx_notC,
        false_and, or_false]
      rw [mul_comm, hcross y x j w₁ hy hx]
      exact G.adj_comm y x
    · have hx_notC : x ∉ C := fun hxC ↦ by
        rcases (he_inl x).mpr hxC with ⟨i, hi⟩
        rw [hx] at hi
        cases hi
      simp only [smigocBlockMatrix_def, Matrix.fromBlocks_apply₂₂, hx_notC, false_and, or_false]
      exact hcliq_adj x y w₁ w₂ hxy hx hy

/-! ### Bordered Star Matrix Avoiding a Finite Forbidden Set -/

/-- Constructs a bordered diagonal matrix with prescribed strictly decreasing eigenvalues `lam`
whose non-zero off-diagonal border vector `b` avoids any finite set `bad` of forbidden values for
its bottom-right diagonal entry `a`. -/
theorem exists_borderedDiag_avoiding_finset {m : ℕ} (hm : 1 ≤ m)
    (lam : Fin (m + 1) → ℝ) (hlam : StrictAnti lam) (bad : Finset ℝ) :
    ∃ (mu : Fin m → ℝ) (b : Fin m → ℝ) (a : ℝ),
      StrictInterlaces lam mu ∧
      (∀ i : Fin m, b i ≠ 0) ∧
      a ∉ bad ∧
      symmSpectrum (borderedDiagMatrix mu b a) = (List.ofFn lam : Multiset ℝ) := by
  let N : ℕ := bad.card + 1
  let idx1 : Fin (m + 1) := ⟨1, by omega⟩
  have hlam01 : lam idx1 < lam 0 := hlam (by rw [Fin.lt_def]; simp [idx1])
  let mkMu : Fin N → Fin m → ℝ := fun s i ↦
    if i.1 = 0 then
      ((s.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam 0 +
        (1 - (s.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam idx1
    else (lam i.castSucc + lam i.succ) / 2
  let mkA : Fin N → ℝ := fun s ↦
    (∑ j : Fin (m + 1), lam j) - (∑ i : Fin m, mkMu s i)
  have hmkA_inj : Function.Injective mkA := by
    intro s₁ s₂ heq
    have hsum_eq : (∑ i : Fin m, mkMu s₁ i) = ∑ i : Fin m, mkMu s₂ i := by
      dsimp [mkA] at heq
      linarith
    let i0 : Fin m := ⟨0, by omega⟩
    have hsplit : ∀ f : Fin m → ℝ,
        (∑ i : Fin m, f i) = f i0 + ∑ i ∈ Finset.univ.erase i0, f i := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
    have herase : (∑ i ∈ Finset.univ.erase i0, mkMu s₁ i) =
        ∑ i ∈ Finset.univ.erase i0, mkMu s₂ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [mkMu, hi0, ↓reduceIte]
    rw [hsplit (mkMu s₁), hsplit (mkMu s₂), herase] at hsum_eq
    have h0_eq : mkMu s₁ i0 = mkMu s₂ i0 := by linarith
    change ((s₁.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam 0 +
        (1 - (s₁.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam idx1 =
      ((s₂.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam 0 +
        (1 - (s₂.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam idx1 at h0_eq
    have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hdiff_ne : lam 0 - lam idx1 ≠ 0 := sub_ne_zero.mpr hlam01.ne'
    have hlin : (((s₁.1 : ℝ) - (s₂.1 : ℝ)) / (N + 1 : ℝ)) * (lam 0 - lam idx1) = 0 := by
      calc
        (((s₁.1 : ℝ) - (s₂.1 : ℝ)) / (N + 1 : ℝ)) * (lam 0 - lam idx1)
            = (((s₁.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam 0 +
                (1 - (s₁.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam idx1) -
              (((s₂.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam 0 +
                (1 - (s₂.1 + 1 : ℝ) / (N + 1 : ℝ)) * lam idx1) := by ring
        _ = 0 := sub_eq_zero.mpr h0_eq
    have hdiv0 := (mul_eq_zero.mp hlin).resolve_right hdiff_ne
    have hsub0 : (s₁.1 : ℝ) - (s₂.1 : ℝ) = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hN_pos.ne'
    have hnat : s₁.1 = s₂.1 := by exact_mod_cast sub_eq_zero.mp hsub0
    exact Fin.ext hnat
  have hex_good : ∃ s : Fin N, mkA s ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.image mkA ⊆ bad := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
      exact hall s
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hmkA_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
    dsimp [N] at hcard_le
    omega
  rcases hex_good with ⟨s, hs_good⟩
  have hint : StrictInterlaces lam (mkMu s) := by
    intro i
    dsimp [mkMu]
    by_cases hi0 : i.1 = 0
    · have hc : i.castSucc = 0 := Fin.ext (by simp [hi0])
      have hs1 : i.succ = idx1 := Fin.ext (by simp [hi0, idx1])
      simp only [hi0, ↓reduceIte]
      rw [hc, hs1]
      have ht_pos : 0 < (s.1 + 1 : ℝ) / (N + 1 : ℝ) := by positivity
      have ht_lt1 : (s.1 + 1 : ℝ) / (N + 1 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        have := s.2
        exact_mod_cast (by omega : s.1 + 1 < N + 1)
      constructor
      · nlinarith
      · nlinarith
    · simp only [hi0, ↓reduceIte]
      have hlt : lam i.succ < lam i.castSucc := hlam (by rw [Fin.lt_def]; dsimp; omega)
      constructor <;> linarith
  have hmu_inj : Function.Injective (mkMu s) := by
    have hstep : ∀ r : Fin (m - 1),
        mkMu s ⟨r.1 + 1, by omega⟩ < mkMu s ⟨r.1, by omega⟩ := by
      intro r
      have h1 := (hint ⟨r.1 + 1, by omega⟩).2
      have h2 := (hint ⟨r.1, by omega⟩).1
      have heq_idx : (⟨r.1 + 1, by omega⟩ : Fin m).castSucc =
          (⟨r.1, by omega⟩ : Fin m).succ := Fin.ext rfl
      rw [heq_idx] at h1
      exact h1.trans h2
    have hanti : StrictAnti (mkMu s) := by
      intro x y hxy
      have hchain : ∀ t : ℕ, (ht : x.1 + t + 1 < m) →
          mkMu s ⟨x.1 + t + 1, ht⟩ < mkMu s x := by
        intro t
        induction t with
        | zero => intro ht; exact hstep ⟨x.1, by omega⟩
        | succ t iht =>
          intro ht
          exact (hstep ⟨x.1 + t + 1, by omega⟩).trans (iht (by omega))
      have hy_eq : y = ⟨x.1 + (y.1 - x.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hy_eq ▸ hchain (y.1 - x.1 - 1) (by omega)
    exact hanti.injective
  rcases exists_borderedDiagMatrix_of_interlaces lam (mkMu s) hint.interlaces hmu_inj with
    ⟨b, a, ha_eq, hb_sq, _, hspec⟩
  have hb_nz : ∀ i : Fin m, b i ≠ 0 := by
    intro i h0
    have hsq0 : b i ^ 2 = 0 := by simp [h0]
    rw [hb_sq i, div_eq_zero_iff] at hsq0
    rcases hsq0 with hnum0 | hden0
    · rw [neg_eq_zero, Finset.prod_eq_zero_iff] at hnum0
      rcases hnum0 with ⟨j, _, hj0⟩
      have heq := sub_eq_zero.mp hj0
      by_cases hle : j.1 ≤ i.1
      · have h1 := (hint i).2
        have h2 := hlam.antitone (show j ≤ i.castSucc by rw [Fin.le_iff_val_le_val]; exact hle)
        linarith
      · have h1 := (hint i).1
        have h2 := hlam.antitone (show i.succ ≤ j by rw [Fin.le_iff_val_le_val]; dsimp; omega)
        linarith
    · rw [Finset.prod_eq_zero_iff] at hden0
      rcases hden0 with ⟨j, hj, hj0⟩
      exact (Finset.mem_erase.mp hj).1 (hmu_inj (sub_eq_zero.mp hj0)).symm
  refine ⟨mkMu s, b, a, hint, hb_nz, ?_, hspec⟩
  rw [ha_eq]
  exact hs_good

/-! ### Cluster-Clique Spectral Realization Theorems and Remarks -/

/-- Core spectral realization engine when $2 \le r \le k$: realizes
$\Lambda = \Lambda_1 + \Lambda_2$ in $\mathcal{S}(G)$ whenever $\Lambda_1$ consists of $n - k + 1$
strictly decreasing eigenvalues and either $r = k$ or $\Lambda_2$ has at least $2$ distinct
elements. -/
private lemma realize_of_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k r : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = r)
    (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (α : Fin (n - k + 1) → ℝ) (hα : StrictAnti α)
    (Λ₂ : Multiset ℝ) (hΛ₂_card : Λ₂.card = k - 1)
    (hΛ₂_cond : r < k → 2 ≤ Λ₂.toFinset.card) :
    ∃ M ∈ G.symmPattern ℝ, symmSpectrum M = (List.ofFn α : Multiset ℝ) + Λ₂ := by
  have hm_ge2 : 2 ≤ n - k := by
    have := hCS.2.1
    omega
  have hnk_eq : (n - k) + k = n := by
    have hCF_le : (Set.toFinite C).toFinset.card + Q.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        intro x hxC hxQ
        exact Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hxC) hxQ
    rw [← Set.ncard_eq_toFinset_card C (Set.toFinite C), hC, hQ.card_eq, hV] at hCF_le
    omega
  rcases exists_borderedDiag_avoiding_finset (m := n - k) (by omega) α hα Λ₂.toFinset with
    ⟨mu, b, a, _, hb_nz, ha_not_fin, hA_spec⟩
  have ha_not : a ∉ Λ₂ := fun h ↦ ha_not_fin (Multiset.mem_toFinset.mpr h)
  have hsupp_cond : (r = k → ∃ z ∈ Λ₂, z ≠ a) ∧ (r < k → a ∉ Λ₂ ∧ 2 ≤ Λ₂.toFinset.card) := by
    refine ⟨fun _ ↦ ?_, fun hlt ↦ ⟨ha_not, hΛ₂_cond hlt⟩⟩
    have hΛ₂_ne : Λ₂ ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hΛ₂_card
      omega
    rcases Multiset.exists_mem_of_ne_zero hΛ₂_ne with ⟨z, hz⟩
    exact ⟨z, hz, fun hza ↦ ha_not (hza ▸ hz)⟩
  rcases exists_clique_matrix_with_support_eigvec hr2 hrk a Λ₂ hΛ₂_card hsupp_cond with
    ⟨B, u, hB_pat, hu_norm, hu_eig, hu_supp, hB_erase⟩
  let A₁ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ := Matrix.diagonal mu
  have hbridge := (smigoc_mem_cluster_symmPattern (hV := hV.trans hnk_eq.symm) hCS hQ hdisj hC hS
    hrk hb_nz hu_supp hB_pat).1
    ⟨Matrix.isSymm_diagonal mu, fun i j hij ↦ Matrix.diagonal_apply_ne _ hij⟩
  let e := clusterCliqueEquiv (hV.trans hnk_eq.symm) hCS hQ hdisj hC hS hrk
  let M : Matrix V V ℝ := (smigocBlockMatrix A₁ b u B).reindex e.symm e.symm
  refine ⟨M, hbridge, ?_⟩
  change ((smigocBlockMatrix A₁ b u B).reindex e.symm e.symm).charpoly.roots = _
  rw [Matrix.charpoly_reindex]
  change symmSpectrum (smigocBlockMatrix A₁ b u B) = _
  rw [symmSpectrum_smigocBlockMatrix A₁ b a B u hu_norm hu_eig]
  have hbord_eq : Matrix.fromBlocks A₁ (Matrix.of fun i (_ : Unit) ↦ b i)
      (Matrix.of fun (_ : Unit) j ↦ b j) (Matrix.of fun _ _ ↦ a) =
      borderedDiagMatrix mu b a := rfl
  rw [hbord_eq, hA_spec, hB_erase]

private lemma ncard_add_finset_card_le_fintype_card {V : Type*} [Fintype V]
    {C : Set V} {Q : Finset V} (hdisj : Disjoint C (Q : Set V)) :
    C.ncard + Q.card ≤ Fintype.card V := by
  classical
  rw [Set.ncard_eq_toFinset_card C (Set.toFinite C)]
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro z hzC hzQ
    exact Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset _).mp hzC) hzQ

/-- **Cluster-Clique Spectral Realization**: let $G$ be a simple graph of order $n$ having a clique
$Q$ of order $k$ disjoint from a cluster $(C, S)$ of sizes $|C| = n - k$ and $|S| = r$ with
$2 \le r \le k$. Then any multiset $\Lambda$ of $n$ real numbers with at least $n - k + 1$ distinct
elements, at least two of which have multiplicity $\ge 2$, is the spectrum of a matrix
$M \in \mathcal{S}(G)$. -/
theorem exists_mem_symmPattern_of_clique_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k r : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = r)
    (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : n - k + 1 ≤ Λ.toFinset.card)
    (hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ.count x ∧ 2 ≤ Λ.count y) :
    ∃ M ∈ G.symmPattern ℝ, symmSpectrum M = Λ := by
  have hnk_eq : (n - k) + k = n := by
    have hCF_le := ncard_add_finset_card_le_fintype_card hdisj
    rw [hC, hQ.card_eq, hV] at hCF_le
    omega
  rcases extract_strictAnti_subset Λ hdist with ⟨α, Λ₂, hα, hαΛ₂, hΛ₂_card⟩
  rcases hmult2 with ⟨x, y, hxy, hx2, hy2⟩
  have hnodup : (List.ofFn α).Nodup := List.nodup_ofFn.mpr hα.injective
  have hcount_le1 : ∀ z : ℝ, Multiset.count z (List.ofFn α : Multiset ℝ) ≤ 1 := by
    intro z
    rw [Multiset.coe_count]
    exact List.nodup_iff_count_le_one.mp hnodup z
  have hx_mem : x ∈ Λ₂ := by
    have hc := congr_arg (Multiset.count x) hαΛ₂
    rw [Multiset.count_add] at hc
    have h1 := hcount_le1 x
    exact Multiset.count_pos.mp (by omega)
  have hy_mem : y ∈ Λ₂ := by
    have hc := congr_arg (Multiset.count y) hαΛ₂
    rw [Multiset.count_add] at hc
    have h1 := hcount_le1 y
    exact Multiset.count_pos.mp (by omega)
  have hΛ₂_dist : 2 ≤ Λ₂.toFinset.card := by
    have hsub : ({x, y} : Finset ℝ) ⊆ Λ₂.toFinset := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Multiset.mem_toFinset]
      rcases hz with rfl | rfl
      · exact hx_mem
      · exact hy_mem
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at hc
    exact hc
  rcases realize_of_decomposition hV hCS hQ hdisj hC hS hr2 hrk α hα Λ₂
    (by rw [hΛ₂_card, hcard]; omega) (fun _ ↦ hΛ₂_dist) with ⟨M, hM, hsp⟩
  exact ⟨M, hM, hsp.trans hαΛ₂⟩

/-- **Surplus-Distinct-Eigenvalues Strengthening**: if $\Lambda$ has **strictly more** than
$n - k + 1$ distinct elements (`n - k + 2 ≤ Λ.toFinset.card`), then the multiplicity-$\ge 2$
condition is unnecessary and $\Lambda$ is realized in $\mathcal{S}(G)$ for all $2 \le r \le k$. -/
theorem exists_mem_symmPattern_of_clique_cluster_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k r : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = r)
    (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : n - k + 2 ≤ Λ.toFinset.card) :
    ∃ M ∈ G.symmPattern ℝ, symmSpectrum M = Λ := by
  have hnk_eq : (n - k) + k = n := by
    have hCF_le := ncard_add_finset_card_le_fintype_card hdisj
    rw [hC, hQ.card_eq, hV] at hCF_le
    omega
  by_cases hr_eq : r = k
  · rcases extract_strictAnti_subset Λ (by omega : n - k + 1 ≤ Λ.toFinset.card) with
      ⟨α, Λ₂, hα, hαΛ₂, hΛ₂_card⟩
    rcases realize_of_decomposition hV hCS hQ hdisj hC hS hr2 hrk α hα Λ₂
      (by rw [hΛ₂_card, hcard]; omega) (fun hlt ↦ (Nat.ne_of_lt hlt hr_eq).elim) with
      ⟨M, hM, hsp⟩
    exact ⟨M, hM, hsp.trans hαΛ₂⟩
  · have hr_lt : r < k := by omega
    have hk3 : 3 ≤ k := by omega
    by_cases hdist3 : n - k + 3 ≤ Λ.toFinset.card
    · rcases extract_strictAnti_subset Λ (by omega : n - k + 1 ≤ Λ.toFinset.card) with
        ⟨α, Λ₂, hα, hαΛ₂, hΛ₂_card⟩
      have hΛ₂_dist : 2 ≤ Λ₂.toFinset.card := by
        have hto : Λ.toFinset ⊆ (List.ofFn α : Multiset ℝ).toFinset ∪ Λ₂.toFinset := by
          rw [← hαΛ₂, Multiset.toFinset_add]
        have hc := Finset.card_le_card hto
        have hc_un := Finset.card_union_le (List.ofFn α : Multiset ℝ).toFinset Λ₂.toFinset
        have hc_α : (List.ofFn α : Multiset ℝ).toFinset.card ≤ n - k + 1 := by
          have := Multiset.toFinset_card_le (List.ofFn α : Multiset ℝ)
          simpa using this
        omega
      rcases realize_of_decomposition hV hCS hQ hdisj hC hS hr2 hrk α hα Λ₂
        (by rw [hΛ₂_card, hcard]; omega) (fun _ ↦ hΛ₂_dist) with ⟨M, hM, hsp⟩
      exact ⟨M, hM, hsp.trans hαΛ₂⟩
    · have hdist_eq : Λ.toFinset.card = n - k + 2 := by omega
      -- Since |Λ| = n ≥ n - k + 3 > |Λ.toFinset|, some z₀ ∈ Λ has multiplicity ≥ 2
      have hex_mult2 : ∃ z₀ ∈ Λ.toFinset, 2 ≤ Λ.count z₀ := by
        by_contra hall
        push Not at hall
        have hsum_card : Λ.card = ∑ z ∈ Λ.toFinset, Λ.count z :=
          (Multiset.toFinset_sum_count_eq Λ).symm
        have hle_sum : (∑ z ∈ Λ.toFinset, Λ.count z) ≤ ∑ _z ∈ Λ.toFinset, 1 := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hlt2 := hall z hz
          omega
        rw [Finset.sum_const, smul_eq_mul, mul_one, hdist_eq] at hle_sum
        omega
      rcases hex_mult2 with ⟨z₀, hz₀_fin, hz₀_cnt⟩
      have herase_card : (Λ.toFinset.erase z₀).card = n - k + 1 := by
        rw [Finset.card_erase_of_mem hz₀_fin, hdist_eq]
        omega
      have hex_w₀ : ∃ w₀, w₀ ∈ Λ.toFinset.erase z₀ :=
        Finset.card_pos.mp (by omega)
      rcases hex_w₀ with ⟨w₀, hw₀_er⟩
      have hw₀_ne : w₀ ≠ z₀ := (Finset.mem_erase.mp hw₀_er).1
      have hw₀_fin : w₀ ∈ Λ.toFinset := (Finset.mem_erase.mp hw₀_er).2
      let S₀ : Finset ℝ := Λ.toFinset.erase w₀
      have hS₀_card : S₀.card = n - k + 1 := by
        rw [Finset.card_erase_of_mem hw₀_fin, hdist_eq]
        omega
      let emb := S₀.orderEmbOfFin hS₀_card
      let α : Fin (n - k + 1) → ℝ := fun i ↦ emb (Fin.rev i)
      have hα : StrictAnti α := fun i j hij ↦ emb.strictMono (Fin.rev_lt_rev.mpr hij)
      have hnodup : (List.ofFn α).Nodup := List.nodup_ofFn.mpr hα.injective
      have hle : (List.ofFn α : Multiset ℝ) ≤ Λ := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ (List.ofFn α : Multiset ℝ)
        · have hc1 : Multiset.count x (List.ofFn α : Multiset ℝ) = 1 := by
            rw [Multiset.coe_count]
            exact List.count_eq_one_of_mem hnodup (Multiset.mem_coe.mp hx)
          rw [hc1]
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
          have hmem : α i ∈ S₀ := Finset.orderEmbOfFin_mem S₀ hS₀_card (Fin.rev i)
          exact Multiset.count_pos.mpr
            (Multiset.mem_toFinset.mp (Finset.erase_subset _ _ hmem))
        · rw [Multiset.count_eq_zero.mpr hx]
          exact Nat.zero_le _
      let Λ₂ : Multiset ℝ := Λ - (List.ofFn α : Multiset ℝ)
      have hαΛ₂ : (List.ofFn α : Multiset ℝ) + Λ₂ = Λ := add_tsub_cancel_of_le hle
      have hΛ₂_card : Λ₂.card = k - 1 := by
        have hc := congr_arg Multiset.card hαΛ₂
        rw [Multiset.card_add, Multiset.coe_card, List.length_ofFn, hcard] at hc
        omega
      have hw₀_not_α : w₀ ∉ (List.ofFn α : Multiset ℝ) := by
        intro hm
        rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hm) with ⟨i, hi_eq⟩
        have hmem : α i ∈ S₀ := Finset.orderEmbOfFin_mem S₀ hS₀_card (Fin.rev i)
        rw [hi_eq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      have hw₀_Λ₂ : w₀ ∈ Λ₂ := by
        have hc := congr_arg (Multiset.count w₀) hαΛ₂
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr hw₀_not_α, zero_add] at hc
        have hw₀_pos : 0 < Λ.count w₀ :=
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hw₀_fin)
        exact Multiset.count_pos.mp (hc ▸ hw₀_pos)
      have hz₀_Λ₂ : z₀ ∈ Λ₂ := by
        have hc := congr_arg (Multiset.count z₀) hαΛ₂
        rw [Multiset.count_add] at hc
        have hc_le1 : Multiset.count z₀ (List.ofFn α : Multiset ℝ) ≤ 1 := by
          rw [Multiset.coe_count]
          exact List.nodup_iff_count_le_one.mp hnodup z₀
        exact Multiset.count_pos.mp (by omega)
      have hΛ₂_dist : 2 ≤ Λ₂.toFinset.card := by
        have hsub : ({w₀, z₀} : Finset ℝ) ⊆ Λ₂.toFinset := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Multiset.mem_toFinset]
          rcases hx with rfl | rfl
          · exact hw₀_Λ₂
          · exact hz₀_Λ₂
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hw₀_ne] at hc
        exact hc
      rcases realize_of_decomposition hV hCS hQ hdisj hC hS hr2 hrk α hα Λ₂ hΛ₂_card
        (fun _ ↦ hΛ₂_dist) with ⟨M, hM, hsp⟩
      exact ⟨M, hM, hsp.trans hαΛ₂⟩

/-- **Full-Neighborhood Cluster Strengthening ($r = k \ge 2$)**: when every vertex of $Q$ is
adjacent to the cluster $C$ (`r = k ≥ 2`), ANY multiset $\Lambda$ of $n$ reals with at least
$n - k + 1$ distinct elements is realized in $\mathcal{S}(G)$ without any multiplicity
requirement. -/
theorem exists_mem_symmPattern_of_clique_full_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n k : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique k Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - k) (hS : S.ncard = k)
    (hk2 : 2 ≤ k) (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : n - k + 1 ≤ Λ.toFinset.card) :
    ∃ M ∈ G.symmPattern ℝ, symmSpectrum M = Λ := by
  have hnk_eq : (n - k) + k = n := by
    have hCF_le := ncard_add_finset_card_le_fintype_card hdisj
    rw [hC, hQ.card_eq, hV] at hCF_le
    omega
  rcases extract_strictAnti_subset Λ hdist with ⟨α, Λ₂, hα, hαΛ₂, hΛ₂_card⟩
  rcases realize_of_decomposition hV hCS hQ hdisj hC hS hk2 le_rfl α hα Λ₂
    (by rw [hΛ₂_card, hcard]; omega) (fun hlt ↦ (lt_irrefl k hlt).elim) with ⟨M, hM, hsp⟩
  exact ⟨M, hM, hsp.trans hαΛ₂⟩

/-- **Star Cluster Specialization**: when $k = 1$ and $r = 1$ ($G \cong K_{1, n - 1}$ with leaf
cluster $C$ of size $n - 1$ and center clique $Q = \{v_0\}$ of size $1$), any multiset $\Lambda$
of $n$ distinct real numbers (`n = n - 1 + 1 ≤ Λ.toFinset.card`) is immediately realized by a
bordered diagonal matrix in $\mathcal{S}(G)$. -/
theorem exists_mem_symmPattern_star_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Set V} {Q : Finset V} {n : ℕ}
    (hV : Fintype.card V = n) (hCS : IsCluster G C S) (hQ : G.IsNClique 1 Q)
    (hdisj : Disjoint C (Q : Set V)) (hC : C.ncard = n - 1) (hS : S.ncard = 1)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : n ≤ Λ.toFinset.card) :
    ∃ M ∈ G.symmPattern ℝ, symmSpectrum M = Λ := by
  have hn3 : 3 ≤ n := by
    have := hCS.2.1
    have hCF_le := ncard_add_finset_card_le_fintype_card hdisj
    rw [hC, hQ.card_eq, hV] at hCF_le
    omega
  have hnk_eq : (n - 1) + 1 = n := by omega
  rcases extract_strictAnti_subset Λ (by omega : n - 1 + 1 ≤ Λ.toFinset.card) with
    ⟨α, U₀, hα, hαU, hU_card⟩
  have hU0 : U₀ = 0 := Multiset.card_eq_zero.mp (by rw [hU_card, hcard]; omega)
  rcases exists_borderedDiag_avoiding_finset (m := n - 1) (by omega) α hα ∅ with
    ⟨mu, b, a, _, hb_nz, _, hA_spec⟩
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hB_top : B ∈ (⊤ : SimpleGraph (Fin 1)).symmPattern ℝ := by
    rw [SimpleGraph.mem_symmPattern_top_iff]
    exact ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hu_supp : ∀ w : Fin 1, u w ≠ 0 ↔ w.1 < 1 := fun w ↦ ⟨fun _ ↦ w.2, fun _ ↦ one_ne_zero⟩
  let A₁ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.diagonal mu
  have hbridge := (smigoc_mem_cluster_symmPattern (hV := hV.trans hnk_eq.symm) hCS hQ hdisj hC hS
    le_rfl hb_nz hu_supp hB_top).1
    ⟨Matrix.isSymm_diagonal mu, fun i j hij ↦ Matrix.diagonal_apply_ne _ hij⟩
  let e := clusterCliqueEquiv (hV.trans hnk_eq.symm) hCS hQ hdisj hC hS le_rfl
  let M : Matrix V V ℝ := (smigocBlockMatrix A₁ b u B).reindex e.symm e.symm
  refine ⟨M, hbridge, ?_⟩
  change ((smigocBlockMatrix A₁ b u B).reindex e.symm e.symm).charpoly.roots = Λ
  rw [Matrix.charpoly_reindex]
  have hsmig_eq : smigocBlockMatrix A₁ b u B =
      (borderedDiagMatrix mu b a).reindex
        (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm)
        (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm) := by
    ext x y
    rcases x with i | w <;> rcases y with j | v <;>
      simp [smigocBlockMatrix_def, borderedDiagMatrix_def, A₁, B, u]
  change (smigocBlockMatrix A₁ b u B).charpoly.roots = Λ
  rw [hsmig_eq, Matrix.charpoly_reindex]
  change symmSpectrum (borderedDiagMatrix mu b a) = Λ
  rw [hA_spec, ← hαU, hU0, add_zero]

/-! ### Exact $r = 1$ Counterexample on Five Vertices -/

/-- Five-vertex graph with pendant twin cluster $C = \{0, 1\}$ attached to vertex $2$ of the
triangle $Q = \{2, 3, 4\}$ (`r = |S| = 1`, `k = 3`, `|C| = 2 = 5 - 3`). -/
def clusterR1CounterexampleGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧ ((u.1 < 2 ∧ v.1 = 2) ∨ (v.1 < 2 ∧ u.1 = 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- **$r = 1$ Obstruction to Unconditional Cluster-Clique Realization**: on
`clusterR1CounterexampleGraph` (`n = 5`, `k = 3`, `C = {0, 1}`, `S = {2}`, `Q = {2, 3, 4}`), all
literal hypotheses at $r = 1 \le k$ hold for $\Lambda_0 = \{0, 0, 1, 2, 2\}$ ($3 = 5 - 3 + 1$
distinct elements, with $0 \ne 2$ both of multiplicity $2$), yet **no** matrix in
$\mathcal{S}(G)$ has spectrum $\Lambda_0$. -/
theorem not_exists_mem_symmPattern_clique_cluster_r_eq_one :
    let G := clusterR1CounterexampleGraph
    let C : Set (Fin 5) := {(0 : Fin 5), 1}
    let S : Set (Fin 5) := {(2 : Fin 5)}
    let Q : Finset (Fin 5) := {2, 3, 4}
    let Λ₀ : Multiset ℝ := ([0, 0, 1, 2, 2] : List ℝ)
    Fintype.card (Fin 5) = 5 ∧
      IsCluster G C S ∧
      G.IsNClique 3 Q ∧
      Disjoint C (Q : Set (Fin 5)) ∧
      C.ncard = 5 - 3 ∧
      S.ncard = 1 ∧
      Λ₀.card = 5 ∧
      5 - 3 + 1 ≤ Λ₀.toFinset.card ∧
      (∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ₀.count x ∧ 2 ≤ Λ₀.count y) ∧
      ¬∃ M ∈ G.symmPattern ℝ, symmSpectrum M = Λ₀ := by
  intro G C S Q Λ₀
  have hC_card : C.ncard = 2 := Set.ncard_pair (by decide)
  have hS_card : S.ncard = 1 := Set.ncard_singleton _
  have hCS : IsCluster G C S := by
    rw [isCluster_iff_eq_setOf_neighborSet_eq]
    refine ⟨by omega, ?_⟩
    ext u
    simp only [C, S, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (u = 0 ∨ u = 1) ↔ G.neighborSet u = {2}
    constructor
    · rintro (rfl | rfl) <;>
        (ext v; fin_cases v <;> simp [G, clusterR1CounterexampleGraph])
    · intro hN
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr rfl
      · dsimp at hN
        have h3 : (3 : Fin 5) ∈ G.neighborSet 2 := by simp [G, clusterR1CounterexampleGraph]
        rw [hN, Set.mem_singleton_iff] at h3
        exact absurd h3 (by decide)
      · dsimp at hN
        have h4 : (4 : Fin 5) ∈ G.neighborSet 3 := by simp [G, clusterR1CounterexampleGraph]
        rw [hN, Set.mem_singleton_iff] at h4
        exact absurd h4 (by decide)
      · dsimp at hN
        have h3 : (3 : Fin 5) ∈ G.neighborSet 4 := by simp [G, clusterR1CounterexampleGraph]
        rw [hN, Set.mem_singleton_iff] at h3
        exact absurd h3 (by decide)
  have hQ : G.IsNClique 3 Q := by
    refine ⟨?_, by decide⟩
    intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [Q, G, clusterR1CounterexampleGraph]
  have hdisj : Disjoint C (Q : Set (Fin 5)) := by
    rw [Set.disjoint_left]
    intro u huC huQ
    fin_cases u <;> simp_all [C, Q]
  have hΛ_dist : 3 ≤ Λ₀.toFinset.card := by
    have hsub : ({0, 1, 2} : Finset ℝ) ⊆ Λ₀.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset]
      rcases hx with rfl | rfl | rfl <;> simp [Λ₀]
    have hc := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset ℝ).card = 3 := by norm_num
    omega
  have hmult2 : ∃ x y : ℝ, x ≠ y ∧ 2 ≤ Λ₀.count x ∧ 2 ≤ Λ₀.count y := by
    refine ⟨0, 2, by norm_num, ?_, ?_⟩ <;> norm_num [Λ₀, List.count_cons]
  refine ⟨by decide, hCS, hQ, hdisj, hC_card, hS_card, by simp [Λ₀], hΛ_dist, hmult2, ?_⟩
  rintro ⟨M, hM, hspec⟩
  rw [G.mem_symmPattern_iff] at hM
  rcases hM with ⟨hMsymm, hMpat⟩
  have hHerm : M.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using hMsymm.apply i j
  have hroots : Multiset.map hHerm.eigenvalues Finset.univ.val = Λ₀ := by
    have hr := hHerm.roots_charpoly_eq_eigenvalues
    change M.charpoly.roots = Multiset.map (id ∘ hHerm.eigenvalues) Finset.univ.val at hr
    rw [Function.id_comp] at hr
    exact hr.symm.trans hspec
  have heig_bounds : ∀ i : Fin 5, 0 ≤ hHerm.eigenvalues i ∧ hHerm.eigenvalues i ≤ 2 := by
    intro i
    have hmem : hHerm.eigenvalues i ∈ Λ₀ := by
      rw [← hroots]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp only [Λ₀, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h <;> (constructor <;> linarith)
  -- Rayleigh bounds: 0 ≤ v ⬝ᵥ (M *ᵥ v) ≤ 2 * (v ⬝ᵥ v)
  have hrayleigh : ∀ v : Fin 5 → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
    intro v
    let U : Matrix (Fin 5) (Fin 5) ℝ := hHerm.eigenvectorUnitary.1
    have hUTU : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
      exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    let w : Fin 5 → ℝ := Uᵀ *ᵥ v
    have hw_norm : v ⬝ᵥ v = ∑ i : Fin 5, (w i) ^ 2 := by
      have h1 : w ⬝ᵥ w = ∑ i : Fin 5, (w i) ^ 2 := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ (sq (w i)).symm
      rw [← h1]
      dsimp [w]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUTU, Matrix.one_mulVec]
    have hw_quad : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin 5, hHerm.eigenvalues i * (w i) ^ 2 := by
      have hM_eq : M = U * Matrix.diagonal hHerm.eigenvalues * Uᵀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
        exact hHerm.spectral_theorem
      conv_lhs => rw [hM_eq]
      rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change w ⬝ᵥ (Matrix.diagonal hHerm.eigenvalues *ᵥ w) = _
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hw_quad, hw_norm, Finset.mul_sum]
    exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (heig_bounds i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_bounds i).2 (sq_nonneg _)⟩
  have hleaf_ne : ∀ i : Fin 5, i.1 < 2 → M i i ≠ 0 ∧ M i i ≠ 2 := by
    intro i hi2
    have hadj_i2 : G.Adj i 2 := ⟨fun h ↦ by subst h; omega, Or.inl ⟨hi2, rfl⟩⟩
    have hMi2 : M i 2 ≠ 0 := (hMpat i 2 (G.ne_of_adj hadj_i2)).mpr hadj_i2
    have hne_i2 : i ≠ 2 := G.ne_of_adj hadj_i2
    have hquad_i : ∀ t : ℝ,
        (Pi.single i (1 : ℝ) + t • Pi.single (2 : Fin 5) (1 : ℝ)) ⬝ᵥ
          (M *ᵥ (Pi.single i (1 : ℝ) + t • Pi.single (2 : Fin 5) (1 : ℝ))) =
        M i i + 2 * t * M i 2 + t ^ 2 * M 2 2 ∧
        (Pi.single i (1 : ℝ) + t • Pi.single (2 : Fin 5) (1 : ℝ)) ⬝ᵥ
          (Pi.single i (1 : ℝ) + t • Pi.single (2 : Fin 5) (1 : ℝ)) = 1 + t ^ 2 := by
      intro t
      have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> omega
      rcases hi01 with rfl | rfl
      · constructor
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.single_apply, hMsymm.apply 2 0]
          ring
        · simp [dotProduct, Fin.sum_univ_five, Pi.single_apply]
          ring
      · constructor
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.single_apply, hMsymm.apply 2 1]
          ring
        · simp [dotProduct, Fin.sum_univ_five, Pi.single_apply]
          ring
    constructor
    · intro hMii0
      let t : ℝ := -M i 2 / (|M 2 2| + 1)
      have hden : 0 < |M 2 2| + 1 := by positivity
      have hlo := (hrayleigh (Pi.single i 1 + t • Pi.single 2 1)).1
      rw [(hquad_i t).1, hMii0, zero_add] at hlo
      have hle_abs : t ^ 2 * M 2 2 ≤ t ^ 2 * |M 2 2| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
      have hexpr : 2 * t * M i 2 + t ^ 2 * |M 2 2| < 0 := by
        dsimp [t]
        have hsq_pos : 0 < M i 2 ^ 2 := sq_pos_of_ne_zero hMi2
        field_simp [hden.ne']
        nlinarith [abs_nonneg (M 2 2)]
      linarith
    · intro hMii2
      let t : ℝ := M i 2 / (|2 - M 2 2| + 1)
      have hden : 0 < |2 - M 2 2| + 1 := by positivity
      have hhi := (hrayleigh (Pi.single i 1 + t • Pi.single 2 1)).2
      rw [(hquad_i t).1, (hquad_i t).2, hMii2] at hhi
      have h1 : 0 ≤ -2 * t * M i 2 + t ^ 2 * (2 - M 2 2) := by linarith
      have h2 : t ^ 2 * (2 - M 2 2) ≤ t ^ 2 * |2 - M 2 2| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
      have hexpr : -2 * t * M i 2 + t ^ 2 * |2 - M 2 2| < 0 := by
        dsimp [t]
        have hsq_pos : 0 < M i 2 ^ 2 := sq_pos_of_ne_zero hMi2
        field_simp [hden.ne']
        nlinarith [abs_nonneg (2 - M 2 2)]
      linarith
  -- Helper extracting a nonzero eigenvector (x₃, x₄) orthogonal to (M 2 3, M 2 4) for λ ∈ {0, 2}
  have hex_eig34 : ∀ lam : ℝ, Λ₀.count lam = 2 → lam = 0 ∨ lam = 2 →
      ∃ u3 u4 : ℝ, (u3 ^ 2 + u4 ^ 2 > 0) ∧
        M 2 3 * u3 + M 2 4 * u4 = 0 ∧
        (M 3 3 - lam) * u3 + M 3 4 * u4 = 0 ∧
        M 4 3 * u3 + (M 4 4 - lam) * u4 = 0 := by
    intro lam hcnt hlam02
    let Nmat : Matrix (Fin 5) (Fin 5) ℝ := M - lam • 1
    have hN_herm : Nmat.IsHermitian := by
      ext i j
      simp only [Nmat, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, star_trivial, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij, hMsymm.apply i j]
    have hN_roots : Nmat.charpoly.roots = Λ₀.map (fun z ↦ z - lam) := by
      let U : Matrix (Fin 5) (Fin 5) ℝ := hHerm.eigenvectorUnitary.1
      have hUTU : Uᵀ * U = 1 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
        exact Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
      have hUUT : U * Uᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUTU
      have hM_eq : M = U * Matrix.diagonal hHerm.eigenvalues * Uᵀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
        exact hHerm.spectral_theorem
      have hN_eq : Nmat = U * Matrix.diagonal (fun i ↦ hHerm.eigenvalues i - lam) * Uᵀ := by
        dsimp [Nmat]
        conv_lhs => rw [hM_eq]
        have h1 : (lam • (1 : Matrix (Fin 5) (Fin 5) ℝ)) =
            U * Matrix.diagonal (fun _ ↦ lam) * Uᵀ := by
          have hd : Matrix.diagonal (fun _ : Fin 5 ↦ lam) = lam • 1 := by
            ext i j
            by_cases hij : i = j <;> simp [hij]
          rw [hd, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUUT]
        rw [h1, ← sub_mul, ← mul_sub]
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij]
      have hN_char : Nmat.charpoly =
          ∏ i : Fin 5, (X - Polynomial.C (hHerm.eigenvalues i - lam)) := by
        rw [hN_eq, mul_assoc, Matrix.charpoly_mul_comm,
          mul_assoc _ Uᵀ U, hUTU, mul_one, Matrix.charpoly_diagonal]
      rw [hN_char, roots_prod_X_sub_C_fin, ← hroots]
      have hfn : (List.ofFn (fun i ↦ hHerm.eigenvalues i - lam) : Multiset ℝ) =
          Multiset.map (fun z ↦ z - lam) (Multiset.map hHerm.eigenvalues Finset.univ.val) := by
        rw [Fin.univ_val_map, Multiset.map_coe, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
        rfl
      exact hfn
    have hN_rank : Nmat.rank = 3 := by
      rw [hN_herm.rank_eq_card_non_zero_eigs]
      have hn_eigs : Multiset.map hN_herm.eigenvalues Finset.univ.val =
          Λ₀.map (fun z ↦ z - lam) := by
        have hr := hN_herm.roots_charpoly_eq_eigenvalues
        change Nmat.charpoly.roots = Multiset.map (id ∘ hN_herm.eigenvalues) Finset.univ.val at hr
        rw [Function.id_comp] at hr
        exact hr.symm.trans hN_roots
      have hc0 :
          Multiset.count (0 : ℝ) (Multiset.map hN_herm.eigenvalues Finset.univ.val) = 2 := by
        rw [hn_eigs]
        rcases hlam02 with rfl | rfl <;> norm_num [Λ₀, List.count_cons]
      rw [Multiset.count_map] at hc0
      have hf0 :
          (Finset.univ.filter (fun i : Fin 5 ↦ (0 : ℝ) = hN_herm.eigenvalues i)).card = 2 := by
        rw [Finset.card_def, Finset.filter_val]
        exact hc0
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i : Fin 5 ↦ (0 : ℝ) = hN_herm.eigenvalues i)
      simp only [Finset.card_univ, Fintype.card_fin] at hcomp
      have hneq : (Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 : ℝ) = hN_herm.eigenvalues i)) =
          Finset.univ.filter (fun i : Fin 5 ↦ hN_herm.eigenvalues i ≠ 0) := by
        ext i; simp [eq_comm]
      rw [hneq, hf0] at hcomp
      have hcard_eq : Fintype.card {i : Fin 5 // hN_herm.eigenvalues i ≠ 0} =
          (Finset.univ.filter (fun i : Fin 5 ↦ hN_herm.eigenvalues i ≠ 0)).card := by
        rw [Fintype.card_subtype]
      rw [hcard_eq]
      omega
    have hker_dim : Module.finrank ℝ (LinearMap.ker Nmat.mulVecLin) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Nmat.mulVecLin
      change Nmat.rank + Module.finrank ℝ (LinearMap.ker Nmat.mulVecLin) =
        Module.finrank ℝ (Fin 5 → ℝ) at hrn
      rw [hN_rank, Module.finrank_pi, Fintype.card_fin] at hrn
      omega
    let K := LinearMap.ker Nmat.mulVecLin
    let ev2 : K →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z.1 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hdim2 := LinearMap.finrank_range_add_finrank_ker ev2
    change Module.finrank ℝ (LinearMap.range ev2) + Module.finrank ℝ (LinearMap.ker ev2) =
      Module.finrank ℝ (LinearMap.ker Nmat.mulVecLin) at hdim2
    have hle1 : Module.finrank ℝ (LinearMap.range ev2) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ev2)
      simpa using this
    have hpos_ker : 0 < Module.finrank ℝ (LinearMap.ker ev2) := by
      rw [hker_dim] at hdim2
      omega
    have hne_bot : LinearMap.ker ev2 ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hpos_ker
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨zK, hz2_zero, hzK_ne⟩
    let z : Fin 5 → ℝ := zK.1
    have hz_ne : z ≠ 0 := fun h0 ↦ hzK_ne (Subtype.ext h0)
    have hz_ker : Nmat *ᵥ z = 0 := LinearMap.mem_ker.mp zK.2
    have hz2 : z 2 = 0 := LinearMap.mem_ker.mp hz2_zero
    have hz_row : ∀ i : Fin 5, (∑ j : Fin 5, Nmat i j * z j) = 0 := fun i ↦
      congr_fun hz_ker i
    have hz0 : z 0 = 0 := by
      have h0 := hz_row 0
      rw [Fin.sum_univ_five] at h0
      have hN01 : Nmat 0 1 = 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          (by decide : (0 : Fin 5) ≠ 1), ↓reduceIte, smul_zero, sub_zero]
        by_contra hne
        have hadj := (hMpat 0 1 (by decide)).mp hne
        simp [G, clusterR1CounterexampleGraph] at hadj
      have hN03 : Nmat 0 3 = 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          (by decide : (0 : Fin 5) ≠ 3), ↓reduceIte, smul_zero, sub_zero]
        by_contra hne
        have hadj := (hMpat 0 3 (by decide)).mp hne
        simp [G, clusterR1CounterexampleGraph] at hadj
      have hN04 : Nmat 0 4 = 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          (by decide : (0 : Fin 5) ≠ 4), ↓reduceIte, smul_zero, sub_zero]
        by_contra hne
        have hadj := (hMpat 0 4 (by decide)).mp hne
        simp [G, clusterR1CounterexampleGraph] at hadj
      rw [hN01, hz2, hN03, hN04] at h0
      simp only [zero_mul, mul_zero, add_zero] at h0
      have hN00_ne : Nmat 0 0 ≠ 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        rcases hlam02 with rfl | rfl
        · simpa using (hleaf_ne 0 (by decide)).1
        · exact sub_ne_zero.mpr (hleaf_ne 0 (by decide)).2
      exact (mul_eq_zero.mp h0).resolve_left hN00_ne
    have hz1 : z 1 = 0 := by
      have h1 := hz_row 1
      rw [Fin.sum_univ_five] at h1
      have hN13 : Nmat 1 3 = 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          (by decide : (1 : Fin 5) ≠ 3), ↓reduceIte, smul_zero, sub_zero]
        by_contra hne
        have hadj := (hMpat 1 3 (by decide)).mp hne
        simp [G, clusterR1CounterexampleGraph] at hadj
      have hN14 : Nmat 1 4 = 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          (by decide : (1 : Fin 5) ≠ 4), ↓reduceIte, smul_zero, sub_zero]
        by_contra hne
        have hadj := (hMpat 1 4 (by decide)).mp hne
        simp [G, clusterR1CounterexampleGraph] at hadj
      rw [hz0, hz2, hN13, hN14] at h1
      simp only [zero_mul, mul_zero, add_zero, zero_add] at h1
      have hN11_ne : Nmat 1 1 ≠ 0 := by
        simp only [Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        rcases hlam02 with rfl | rfl
        · simpa using (hleaf_ne 1 (by decide)).1
        · exact sub_ne_zero.mpr (hleaf_ne 1 (by decide)).2
      exact (mul_eq_zero.mp h1).resolve_left hN11_ne
    have hsq34 : 0 < z 3 ^ 2 + z 4 ^ 2 := by
      by_contra hle0
      have h30 : z 3 = 0 := by nlinarith [sq_nonneg (z 3), sq_nonneg (z 4)]
      have h40 : z 4 = 0 := by nlinarith [sq_nonneg (z 3), sq_nonneg (z 4)]
      apply hz_ne
      ext i
      fin_cases i <;> assumption
    have hr2 := hz_row 2
    have hr3 := hz_row 3
    have hr4 := hz_row 4
    rw [Fin.sum_univ_five, hz0, hz1, hz2] at hr2 hr3 hr4
    simp only [mul_zero, zero_add, Nmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      (by decide : (2 : Fin 5) ≠ 3), (by decide : (2 : Fin 5) ≠ 4),
      (by decide : (3 : Fin 5) ≠ 4), (by decide : (4 : Fin 5) ≠ 3),
      ↓reduceIte, sub_zero, smul_eq_mul, mul_one] at hr2 hr3 hr4
    exact ⟨z 3, z 4, hsq34, hr2, hr3, hr4⟩
  rcases hex_eig34 0 (by norm_num [Λ₀, List.count_cons]) (Or.inl rfl) with
    ⟨x3, x4, hx_pos, hx_2, hx_3, hx_4⟩
  rcases hex_eig34 2 (by norm_num [Λ₀, List.count_cons]) (Or.inr rfl) with
    ⟨y3, y4, hy_pos, hy_2, hy_3, hy_4⟩
  have hM34_symm : M 4 3 = M 3 4 := hMsymm.apply 3 4
  have horth : x3 * y3 + x4 * y4 = 0 := by
    have hlin : 2 * (x3 * y3 + x4 * y4) =
        y3 * ((M 3 3 - 0) * x3 + M 3 4 * x4) + y4 * (M 4 3 * x3 + (M 4 4 - 0) * x4) -
        x3 * ((M 3 3 - 2) * y3 + M 3 4 * y4) - x4 * (M 4 3 * y3 + (M 4 4 - 2) * y4) := by
      rw [hM34_symm]
      ring
    rw [hx_3, hx_4, hy_3, hy_4] at hlin
    linarith
  have hdet_ne : x3 * y4 - x4 * y3 ≠ 0 := by
    intro h0
    have hid : (x3 * y3 + x4 * y4) ^ 2 + (x3 * y4 - x4 * y3) ^ 2 =
        (x3 ^ 2 + x4 ^ 2) * (y3 ^ 2 + y4 ^ 2) := by ring
    rw [horth, h0] at hid
    have hprod_pos : 0 < (x3 ^ 2 + x4 ^ 2) * (y3 ^ 2 + y4 ^ 2) := mul_pos hx_pos hy_pos
    linarith
  have hM23_mul : M 2 3 * (x3 * y4 - x4 * y3) = 0 := by
    calc
      M 2 3 * (x3 * y4 - x4 * y3)
          = y4 * (M 2 3 * x3 + M 2 4 * x4) - x4 * (M 2 3 * y3 + M 2 4 * y4) := by ring
      _ = 0 := by rw [hx_2, hy_2]; ring
  have hM23_zero : M 2 3 = 0 := (mul_eq_zero.mp hM23_mul).resolve_right hdet_ne
  have hadj23 : G.Adj 2 3 := by simp [G, clusterR1CounterexampleGraph]
  exact (hMpat 2 3 (by decide)).mpr hadj23 hM23_zero

/-! ### Single-Edge-Deleted Complete Graph Realizations -/

/-- **Single-Edge-Deleted Complete Graph Realization**: let $G = K_V - \{s(u_0, v_0)\}$ be obtained
from the complete graph on $V$ (`|V| = n`) by deleting a single edge ($u_0 \ne v_0$). Then every
multiset $\Lambda$ of $n$ real numbers with at least $3$ distinct elements is the spectrum of a
matrix $M \in \mathcal{S}(G)$. -/
theorem exists_mem_symmPattern_deleteSingleEdge_of_three_le {V : Type*} [Fintype V]
    [DecidableEq V] {u₀ v₀ : V} (huv : u₀ ≠ v₀) {n : ℕ} (hV : Fintype.card V = n)
    (Λ : Multiset ℝ) (hcard : Λ.card = n) (hdist : 3 ≤ Λ.toFinset.card) :
    ∃ M ∈ ((⊤ : SimpleGraph V).deleteEdges {s(u₀, v₀)}).symmPattern ℝ,
      symmSpectrum M = Λ := by
  let G : SimpleGraph V := (⊤ : SimpleGraph V).deleteEdges {s(u₀, v₀)}
  have hn3 : 3 ≤ n := by
    have := Multiset.toFinset_card_le Λ
    omega
  by_cases hn_eq3 : n = 3
  · subst hn_eq3
    rcases extract_strictAnti_subset Λ hdist with ⟨α, U₀, hα, hαU, hU_card⟩
    have hU0 : U₀ = 0 := Multiset.card_eq_zero.mp (by rw [hU_card, hcard])
    let mu : Fin 2 → ℝ := fun i ↦ (α i.castSucc + α i.succ) / 2
    have hint : StrictInterlaces α mu := by
      intro i
      have hlt : α i.succ < α i.castSucc := hα (by rw [Fin.lt_def]; dsimp; omega)
      dsimp [mu]
      constructor <;> linarith
    rcases exists_isJacobiMatrix_of_strictInterlaces (k := 2) (by omega) α mu hint with
      ⟨J, hJ, _, hJ_spec, _, _, _, _⟩
    have hrem_card : (Finset.univ.erase u₀ |>.erase v₀).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hV]
    rcases Finset.card_eq_one.mp hrem_card with ⟨w₀, hw₀_eq⟩
    have hw₀_mem : w₀ ∈ (Finset.univ.erase u₀).erase v₀ := by rw [hw₀_eq]; simp
    have hwv : w₀ ≠ v₀ := (Finset.mem_erase.mp hw₀_mem).1
    have hwu : w₀ ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₀_mem).2).1
    let f : Fin 3 → V
      | 0 => u₀
      | 1 => w₀
      | 2 => v₀
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, huv.symm, hwu.symm, hwv.symm]
    let e : Fin 3 ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hV]⟩)
    let M : Matrix V V ℝ := J.reindex e e
    have hJ_pat := hJ.mem_symmPattern_pathGraph
    rw [(SimpleGraph.pathGraph 3).mem_symmPattern_iff] at hJ_pat
    have hM_pat : M ∈ G.symmPattern ℝ := by
      rw [G.mem_symmPattern_iff]
      refine ⟨hJ_pat.1.submatrix e.symm, fun x y hxy ↦ ?_⟩
      simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hJ_pat.2 (e.symm x) (e.symm y) (e.symm.injective.ne hxy)]
      have hx_e := e.apply_symm_apply x
      have hy_e := e.apply_symm_apply y
      generalize e.symm x = ix at hx_e hxy ⊢
      generalize e.symm y = iy at hy_e hxy ⊢
      rw [← hx_e, ← hy_e]
      change (SimpleGraph.pathGraph 3).Adj ix iy ↔ G.Adj (f ix) (f iy)
      fin_cases ix <;> fin_cases iy <;>
        simp_all [SimpleGraph.pathGraph_adj, G, SimpleGraph.deleteEdges_adj, f,
          huv.symm, hwu.symm, hwv.symm]
    refine ⟨M, hM_pat, ?_⟩
    change (J.reindex e e).charpoly.roots = Λ
    rw [Matrix.charpoly_reindex]
    change symmSpectrum J = Λ
    rw [hJ_spec, ← hαU, hU0, add_zero]
  · have hn4 : 4 ≤ n := by omega
    let C : Set V := {u₀, v₀}
    let S : Set V := Cᶜ
    let Q : Finset V := (Set.toFinite Cᶜ).toFinset
    have hC_card : C.ncard = n - (n - 2) := by
      have h2 : C.ncard = 2 := Set.ncard_pair huv
      omega
    have hS_card : S.ncard = n - 2 := by
      have hc := Set.ncard_add_ncard_compl C
      have h2 : C.ncard = 2 := Set.ncard_pair huv
      rw [Nat.card_eq_fintype_card, hV, h2] at hc
      dsimp [S]
      omega
    have hCS : IsCluster G C S := by
      rw [isCluster_iff_eq_setOf_neighborSet_eq]
      refine ⟨by rw [Set.ncard_pair huv], ?_⟩
      ext x
      change x ∈ C ↔ G.neighborSet x = S
      constructor
      · intro hxC
        ext y
        simp only [SimpleGraph.mem_neighborSet, G, SimpleGraph.deleteEdges_adj,
          SimpleGraph.top_adj, Set.mem_singleton_iff, Sym2.eq_iff, S, C, Set.mem_compl_iff,
          Set.mem_insert_iff]
        rcases hxC with rfl | rfl
        · constructor
          · rintro ⟨hne, hpair⟩ (rfl | rfl)
            · exact hne rfl
            · exact hpair (Or.inl ⟨rfl, rfl⟩)
          · intro hy
            push Not at hy
            refine ⟨hy.1.symm, fun hp ↦ ?_⟩
            rcases hp with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact hy.2 h2
            · exact huv h1
        · constructor
          · rintro ⟨hne, hpair⟩ (rfl | rfl)
            · exact hpair (Or.inr ⟨rfl, rfl⟩)
            · exact hne rfl
          · intro hy
            push Not at hy
            refine ⟨hy.2.symm, fun hp ↦ ?_⟩
            rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact huv h1.symm
            · exact hy.1 h2
      · intro hNx
        by_contra hx_notC
        have hadj_xu : G.Adj x u₀ := by
          simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
            Sym2.eq_iff]
          have hxu : x ≠ u₀ := fun h ↦ hx_notC (Or.inl h)
          have hxv : x ≠ v₀ := fun h ↦ hx_notC (Or.inr h)
          refine ⟨hxu, fun hp ↦ ?_⟩
          rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxu h1
          · exact hxv h1
        have hu_in_S : u₀ ∈ S := hNx ▸ hadj_xu
        exact hu_in_S (Or.inl rfl)
    have hQ : G.IsNClique (n - 2) Q := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        have hx' : x ∉ C := by simpa [Q] using hx
        have hy' : y ∉ C := by simpa [Q] using hy
        simp only [G, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]
        refine ⟨hxy, fun hp ↦ ?_⟩
        rcases hp with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hx' (Or.inl rfl)
        · exact hy' (Or.inl rfl)
      · rw [← Set.ncard_eq_toFinset_card Cᶜ (Set.toFinite Cᶜ)]
        exact hS_card
    have hdisj : Disjoint C (Q : Set V) := by
      rw [Set.disjoint_left]
      intro x hxC hxQ
      have hx' : x ∉ C := by simpa [Q] using hxQ
      exact hx' hxC
    exact exists_mem_symmPattern_of_clique_full_cluster hV hCS hQ hdisj hC_card hS_card
      (by omega) Λ hcard (by omega)

/-- **Three-Vertex Single-Edge-Deleted Characterization**: when $|V| = 3$ and $u_0 \ne v_0$,
a matrix $M \in \mathcal{S}(K_V - \{s(u_0, v_0)\})$ always has exactly $3$ distinct eigenvalues,
and a $3$-element multiset $\Lambda$ is realized in $\mathcal{S}(K_V - \{s(u_0, v_0)\})$ if and
only if $\Lambda$ has $3$ distinct elements. -/
theorem mem_symmPattern_deleteSingleEdge_card_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hV : Fintype.card V = 3) :
    let G := (⊤ : SimpleGraph V).deleteEdges {s(u₀, v₀)}
    (∀ M ∈ G.symmPattern ℝ, distinctEigenvalueCount M = 3) ∧
      ∀ Λ : Multiset ℝ, Λ.card = 3 →
        ((∃ M ∈ G.symmPattern ℝ, symmSpectrum M = Λ) ↔ Λ.toFinset.card = 3) := by
  intro G
  have hmin : G.minDistinctEigenvalues = 3 := by
    have h := minDistinctEigenvalues_deleteSingleEdge (V := V) huv
    simp only [hV, (by decide : 3 ≠ 2), ↓reduceIte] at h
    exact h
  have hall3 : ∀ M ∈ G.symmPattern ℝ, distinctEigenvalueCount M = 3 := by
    intro M hM
    have hge : 3 ≤ distinctEigenvalueCount M := by
      rw [← hmin, minDistinctEigenvalues_eq_sInf_distinctEigenvalueCount]
      exact Nat.sInf_le ⟨M, hM, rfl⟩
    have hle : distinctEigenvalueCount M ≤ 3 := by
      have h1 := Multiset.toFinset_card_le (symmSpectrum M)
      have hsplits : M.charpoly.Splits := by
        have hHerm : M.IsHermitian := by
          rw [G.mem_symmPattern_iff] at hM
          ext i j
          simpa [Matrix.conjTranspose_apply] using hM.1.apply i j
        exact hHerm.splits_charpoly
      have hdeg : (symmSpectrum M).card = 3 := by
        change M.charpoly.roots.card = 3
        rw [Polynomial.splits_iff_card_roots.mp hsplits, Matrix.charpoly_natDegree_eq_dim, hV]
      rw [distinctEigenvalueCount_eq_card_toFinset]
      omega
    omega
  refine ⟨hall3, fun Λ hcard ↦ ⟨?_, fun h3 ↦
    exists_mem_symmPattern_deleteSingleEdge_of_three_le huv hV Λ hcard (by omega)⟩⟩
  rintro ⟨M, hM, rfl⟩
  exact hall3 M hM

end Papers.arxiv_2303_09739

end
