module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athmakoori Prashant, S. Francis Raj, M.
   Gokulnath, "Linear $\chi$-binding functions for $\{P_3\cup P_2, gem\}$-free graphs",
   arXiv:2305.11757, https://arxiv.org/abs/2305.11757v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11757.Preliminaries

/-!
# Main Theorem: $2\omega(G)$ $\chi$-Bound for $\{P_3 \cup P_2, \text{gem}\}$-Free Graphs

This module formalizes Theorem 3.4 (`\label{p2p3gem}`, `p2p3gem_13.tex:272-389`) of Athmakoori
Prashant, S. Francis Raj, and M. Gokulnath, *"Linear $\chi$-binding functions for
$\{P_3\cup P_2, gem\}$-free graphs"* (`arXiv:2305.11757v1`), proving that every finite
$\{P_3 \cup P_2, \text{gem}\}$-free graph $G$ satisfies $\chi(G) \le 2\omega(G)$:

1. **Claim 1** (`p2p3gem_13.tex:282-296`): If $C_{r,s} \neq \emptyset$ for some $3 \le r < s \le
   \omega(G)$, then for any $j, \ell \ge 3$, $[C'_{1,j} \cup C'_{2,\ell}, \{v_r, v_s\} \cup
   C_{r,s}]$ is complete (`claim_1_adj_vr_vs_of_mem_cellCPrime_one`,
   `claim_1_adj_vr_vs_of_mem_cellCPrime_two`, `claim_1_adj_cellC_of_mem_cellCPrime_one`,
   `claim_1_adj_cellC_of_mem_cellCPrime_two`, `claim_1_isCompleteBetween`).
2. **Base case $\omega(G) \le 2$** (`p2p3gem_13.tex:298-299`):
   `colorable_two_mul_cliqueNum_of_cliqueNum_le_two`.
3. **Case 1** (`p2p3gem_13.tex:303-325`): When $C_{r,s} \neq \emptyset$ for some $r \ge 3$,
   coloring each $C'_{i,j}$ with colors from $D_{i,j}$ and each $C_{i,j} \setminus C'_{i,j}$ with
   color $i$ yields a proper $\omega(G)$-coloring of $V(G) \setminus C_{1,2}$
   (`case_1_not_adj_cellCPrime_of_same_color`, `case_1_not_adj_sdiff_cellCPrime`,
   `case_1_colorable_compl_cellC_one_two`, `case_1_colorable_two_mul_cliqueNum`).
4. **Case 2** (`p2p3gem_13.tex:327-388`): When $C_{r,s} = \emptyset$ for all $r \ge 3$:
   - Disjointness of $N_A(C'_{1,j})$ and $N_A(C'_{2,\ell})$ when $D_{1,j} \cap D_{2,\ell} \neq
     \emptyset$ (`case_2_disjoint_cliqueNeighbors_of_inter_cellD_nonempty`).
   - **Case 2.1** (`|D_{1,j} \cap D_{2,\ell}| \ge 2`, `p2p3gem_13.tex:345-362`):
     Completeness of $[C'_{1,j}, C'_{2,\ell}]$ (`case_2_1_isCompleteBetween_cellCPrime`),
     clique-number bound (`case_2_1_cliqueNum_add_cliqueNum_le`), and $2\omega(G)$-colorability
     (`case_2_1_colorable_two_mul_cliqueNum`).
   - **Case 2.2** (`|D_{1,j} \cap D_{2,\ell}| = 1`, `p2p3gem_13.tex:363-388`):
     Unique non-neighbor in any $\omega(G)$-clique $S \subseteq C_{1,2}$ for each $a \in C_{1,j}$
     (`case_2_2_existsUnique_not_adj_of_mem_cellC_one`), coincidence of non-neighbors across
     non-adjacent vertices in $C'_{1,j}$ (`case_2_2_eq_not_adj_of_not_adj`), and
     $2\omega(G)$-colorability sharing color $\omega(G) + 1$ between $C'_{1,j}$ and $C_{1,2}$
     (`case_2_2_colorable_two_mul_cliqueNum`).
5. **Theorem 3.4** (`\label{p2p3gem}`, `p2p3gem_13.tex:272-274`):
   `theorem_3_4_colorable_two_mul_cliqueNum`, `theorem_3_4_chromaticNumber_le_two_mul_cliqueNum`,
   `isChiBoundedClassWith_p3UnionP2Graph_gemGraph_two_mul`, and
   `isChiBoundedClass_p3UnionP2Graph_gemGraph`.
-/

public section

namespace Papers.arxiv_2305_11757

open SimpleGraph

noncomputable section

variable {V : Type*}

/-! ### 1. Claim 1 (`p2p3gem_13.tex:282-296`) -/

private theorem claim_1_adj_vx_aux {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {i i' j r s x : ℕ} (hii' : (i = 1 ∧ i' = 2) ∨ (i = 2 ∧ i' = 1))
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    (hx : x = r ∨ x = s)
    {a b : V} (ha : a ∈ cellC G v r s) (hb : b ∈ cellCPrime G v i j) :
    G.Adj b (v x) := by
  by_contra hnbx
  have hP3 : IsEmpty (p3UnionP2Graph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have hGem_emp : IsEmpty (gemGraph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hrs' := mem_indexSetL_iff.mp hrs
  have hi1 : 1 ≤ i := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hi2 : i ≤ 2 := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hi'1 : 1 ≤ i' := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hi'2 : i' ≤ 2 := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hii'_ne : i ≠ i' := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hx3 : 3 ≤ x := by rcases hx with rfl | rfl <;> omega
  have hx1 : 1 ≤ x := by omega
  have hx_le : x ≤ G.cliqueNum := by rcases hx with rfl | rfl <;> omega
  have hi_le : i ≤ G.cliqueNum := le_trans hi2 (le_trans (by omega) hx_le)
  have hi'_le : i' ≤ G.cliqueNum := le_trans hi'2 (le_trans (by omega) hx_le)
  have hnax : ¬ G.Adj a (v x) := by
    rcases hx with rfl | rfl
    · exact not_adj_vi_of_mem_cellC ha
    · exact not_adj_vj_of_mem_cellC ha
  have hai : G.Adj a (v i) :=
    adj_v_of_mem_cellC ha hi1 (by omega) (by omega) (by omega)
  have hai' : G.Adj a (v i') :=
    adj_v_of_mem_cellC ha hi'1 (by omega) (by omega) (by omega)
  have hanti_x : G.IsAntiCompleteBetween (cellC G v i j) {v x} :=
    lemma_3_3_i_isAntiCompleteBetween_cellC hG hv hij hj3 hx1 hx_le hb hnbx
  have hno_au : ∀ u ∈ cellC G v i j, ¬ G.Adj a u := by
    intro u hu hau
    have hui' : G.Adj u (v i') :=
      adj_v_of_mem_cellC hu hi'1 (by omega) hii'_ne.symm (by omega)
    have hnux : ¬ G.Adj u (v x) := hanti_x hu (Set.mem_singleton (v x))
    have emb : gemGraph ↪g G :=
      gemGraphEmbedding hui'.symm hai'.symm
        (hv.adj hi'1 hi'_le hi1 hi_le hii'_ne.symm)
        (hv.adj hi'1 hi'_le hx1 hx_le (by omega))
        hau.symm hai (hv.adj hi1 hi_le hx1 hx_le (by omega))
        (not_adj_vi_of_mem_cellC hu) hnux hnax
    exact hGem_emp.false emb
  rw [mem_cellCPrime_iff] at hb
  rcases hb with ⟨hbC, c, hcC, hbc⟩
  have ha_ne_vx : a ≠ v x := fun h ↦
    notMem_cliqueSet_of_mem_cellC ha (h ▸ v_mem_cliqueSet v hx1 hx_le)
  have emb : p3UnionP2Graph ↪g G :=
    p3UnionP2GraphEmbedding hai (hv.adj hi1 hi_le hx1 hx_le (by omega)) ha_ne_vx hnax hbc
      (hno_au b hbC) (hno_au c hcC)
      (fun h ↦ not_adj_vi_of_mem_cellC hbC h.symm)
      (fun h ↦ not_adj_vi_of_mem_cellC hcC h.symm)
      (fun h ↦ hanti_x hbC (Set.mem_singleton (v x)) h.symm)
      (fun h ↦ hanti_x hcC (Set.mem_singleton (v x)) h.symm)
  exact hP3.false emb

private theorem claim_1_adj_cellC_aux {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {i i' j r s : ℕ} (hii' : (i = 1 ∧ i' = 2) ∨ (i = 2 ∧ i' = 1))
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    {a b : V} (ha : a ∈ cellC G v r s) (hb : b ∈ cellCPrime G v i j) :
    G.Adj b a := by
  by_contra hnba
  have hGem_emp : IsEmpty (gemGraph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hrs' := mem_indexSetL_iff.mp hrs
  have hi1 : 1 ≤ i := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hi2 : i ≤ 2 := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hi'1 : 1 ≤ i' := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hi'2 : i' ≤ 2 := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hii'_ne : i ≠ i' := by rcases hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hr_le : r ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hrs'.2.1 hrs'.2.2)
  have hi_le : i ≤ G.cliqueNum := le_trans hi2 (le_trans (by omega) hr_le)
  have hi'_le : i' ≤ G.cliqueNum := le_trans hi'2 (le_trans (by omega) hr_le)
  have hbr : G.Adj b (v r) :=
    claim_1_adj_vx_aux hG hv hii' hij hj3 hrs hr3 (Or.inl rfl) ha hb
  have hbC : b ∈ cellC G v i j := cellCPrime_subset_cellC G v i j hb
  have hai : G.Adj a (v i) :=
    adj_v_of_mem_cellC ha hi1 (by omega) (by omega) (by omega)
  have hai' : G.Adj a (v i') :=
    adj_v_of_mem_cellC ha hi'1 (by omega) (by omega) (by omega)
  have hbi' : G.Adj b (v i') :=
    adj_v_of_mem_cellC hbC hi'1 (by omega) hii'_ne.symm (by omega)
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hai'.symm
      (hv.adj hi'1 hi'_le hi1 hi_le hii'_ne.symm)
      (hv.adj hi'1 hi'_le hrs'.1 hr_le (by omega))
      hbi'.symm
      hai (hv.adj hi1 hi_le hrs'.1 hr_le (by omega)) hbr.symm
      (not_adj_vi_of_mem_cellC ha) (fun h ↦ hnba h.symm)
      (fun h ↦ not_adj_vi_of_mem_cellC hbC h.symm)
  exact hGem_emp.false emb

/-- **Claim 1** (`p2p3gem_13.tex:282-292`), part 1:
If $C_{r,s} \neq \emptyset$ for $(r, s) \in L$ with $r \ge 3$, then for any $(1, j) \in L$ with
$j \ge 3$ and $b \in C'_{1,j}$, $b v_r \in E(G)$ and $b v_s \in E(G)$. -/
theorem claim_1_adj_vr_vs_of_mem_cellCPrime_one {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j r s : ℕ} (h1j : (1, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    (hne : (cellC G v r s).Nonempty) {b : V} (hb : b ∈ cellCPrime G v 1 j) :
    G.Adj b (v r) ∧ G.Adj b (v s) := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨claim_1_adj_vx_aux hG hv (Or.inl ⟨rfl, rfl⟩) h1j hj3 hrs hr3 (Or.inl rfl) ha hb,
    claim_1_adj_vx_aux hG hv (Or.inl ⟨rfl, rfl⟩) h1j hj3 hrs hr3 (Or.inr rfl) ha hb⟩

/-- **Claim 1** (`p2p3gem_13.tex:282-293`), part 2:
If $C_{r,s} \neq \emptyset$ for $(r, s) \in L$ with $r \ge 3$, then for any $(2, \ell) \in L$ with
$\ell \ge 3$ and $b \in C'_{2,\ell}$, $b v_r \in E(G)$ and $b v_s \in E(G)$. -/
theorem claim_1_adj_vr_vs_of_mem_cellCPrime_two {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {ℓ r s : ℕ} (h2ℓ : (2, ℓ) ∈ indexSetL G) (hℓ3 : 3 ≤ ℓ)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    (hne : (cellC G v r s).Nonempty) {b : V} (hb : b ∈ cellCPrime G v 2 ℓ) :
    G.Adj b (v r) ∧ G.Adj b (v s) := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨claim_1_adj_vx_aux hG hv (Or.inr ⟨rfl, rfl⟩) h2ℓ hℓ3 hrs hr3 (Or.inl rfl) ha hb,
    claim_1_adj_vx_aux hG hv (Or.inr ⟨rfl, rfl⟩) h2ℓ hℓ3 hrs hr3 (Or.inr rfl) ha hb⟩

/-- **Claim 1** (`p2p3gem_13.tex:294-296`), part 3:
For $(1, j) \in L$ with $j \ge 3$ and $(r, s) \in L$ with $r \ge 3$, every $b \in C'_{1,j}$ and
$a \in C_{r,s}$ satisfy $b a \in E(G)$. -/
theorem claim_1_adj_cellC_of_mem_cellCPrime_one {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j r s : ℕ} (h1j : (1, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    {a b : V} (ha : a ∈ cellC G v r s) (hb : b ∈ cellCPrime G v 1 j) :
    G.Adj b a := by
  exact claim_1_adj_cellC_aux hG hv (Or.inl ⟨rfl, rfl⟩) h1j hj3 hrs hr3 ha hb

/-- **Claim 1** (`p2p3gem_13.tex:294-296`), part 4:
For $(2, \ell) \in L$ with $\ell \ge 3$ and $(r, s) \in L$ with $r \ge 3$, every
$b \in C'_{2,\ell}$ and $a \in C_{r,s}$ satisfy $b a \in E(G)$. -/
theorem claim_1_adj_cellC_of_mem_cellCPrime_two {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {ℓ r s : ℕ} (h2ℓ : (2, ℓ) ∈ indexSetL G) (hℓ3 : 3 ≤ ℓ)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    {a b : V} (ha : a ∈ cellC G v r s) (hb : b ∈ cellCPrime G v 2 ℓ) :
    G.Adj b a := by
  exact claim_1_adj_cellC_aux hG hv (Or.inr ⟨rfl, rfl⟩) h2ℓ hℓ3 hrs hr3 ha hb

/-- **Claim 1** (`p2p3gem_13.tex:282-296`), full completeness form:
For $(1, j), (2, \ell), (r, s) \in L$ with $j, \ell, r \ge 3$ and $C_{r,s} \neq \emptyset$,
$[C'_{1,j} \cup C'_{2,\ell}, \{v_r, v_s\} \cup C_{r,s}]$ is complete. -/
theorem claim_1_isCompleteBetween {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j ℓ r s : ℕ} (h1j : (1, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (h2ℓ : (2, ℓ) ∈ indexSetL G) (hℓ3 : 3 ≤ ℓ)
    (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r)
    (hne : (cellC G v r s).Nonempty) :
    G.IsCompleteBetween (cellCPrime G v 1 j ∪ cellCPrime G v 2 ℓ)
      ({v r, v s} ∪ cellC G v r s) := by
  intro b hb y hy
  rcases hb with hb1 | hb2
  · rcases hy with (rfl | rfl) | hyC
    · exact (claim_1_adj_vr_vs_of_mem_cellCPrime_one hG hv h1j hj3 hrs hr3 hne hb1).1
    · exact (claim_1_adj_vr_vs_of_mem_cellCPrime_one hG hv h1j hj3 hrs hr3 hne hb1).2
    · exact claim_1_adj_cellC_of_mem_cellCPrime_one hG hv h1j hj3 hrs hr3 hyC hb1
  · rcases hy with (rfl | rfl) | hyC
    · exact (claim_1_adj_vr_vs_of_mem_cellCPrime_two hG hv h2ℓ hℓ3 hrs hr3 hne hb2).1
    · exact (claim_1_adj_vr_vs_of_mem_cellCPrime_two hG hv h2ℓ hℓ3 hrs hr3 hne hb2).2
    · exact claim_1_adj_cellC_of_mem_cellCPrime_two hG hv h2ℓ hℓ3 hrs hr3 hyC hb2

/-! ### 2. Base Case $\omega(G) \le 2$ and Master Coloring Extension (`p2p3gem_13.tex:278-325`) -/

/-- When $\omega(G) \le 2$, every finite $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$ is
$2\omega(G)$-colorable (`p2p3gem_13.tex:298-299`). -/
theorem colorable_two_mul_cliqueNum_of_cliqueNum_le_two [Finite V] {G : SimpleGraph V}
    (hG : IsP3UnionP2GemFree G) (hω : G.cliqueNum ≤ 2) :
    G.Colorable (2 * G.cliqueNum) := by
  exact (prop_3_1_colorable_three_mul_cliqueNum_sub_two hG).mono (by omega)

/-- In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, if $(i, j), (k, \ell) \in L'$,
$a \in C_{i,j} \setminus C'_{i,j}$, and $b \in C'_{k,\ell}$ satisfies $b v_i \notin E(G)$, then
$a b \notin E(G)$ (`p2p3gem_13.tex:318-324`). -/
theorem case_1_not_adj_sdiff_cellCPrime {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {i j k ℓ : ℕ} (hij : (i, j) ∈ indexSetLPrime G) (hkℓ : (k, ℓ) ∈ indexSetLPrime G)
    {a b : V} (ha : a ∈ cellC G v i j \ cellCPrime G v i j)
    (hb : b ∈ cellCPrime G v k ℓ) (hnbi : ¬ G.Adj b (v i)) :
    ¬ G.Adj a b := by
  intro hab
  have hGem : IsGemFree G := by
    rw [isGemFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hGem_emp : IsEmpty (gemGraph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hij' := mem_indexSetLPrime_iff.mp hij
  have hkℓ' := mem_indexSetLPrime_iff.mp hkℓ
  have hij_L : (i, j) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hij'.1, hij'.2.1, hij'.2.2.1⟩
  have hkℓ_L : (k, ℓ) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hkℓ'.1, hkℓ'.2.1, hkℓ'.2.2.1⟩
  have hbC : b ∈ cellC G v k ℓ := cellCPrime_subset_cellC G v k ℓ hb
  have hki_le : k ≤ i := by
    by_contra hik
    exact hnbi (adj_v_of_mem_cellC hbC hij'.1 (by omega) (by omega) (by omega))
  rcases eq_or_lt_of_le hki_le with rfl | hki
  · by_cases hjℓ : j = ℓ
    · subst hjℓ
      exact not_adj_of_mem_cellC_sdiff_cellCPrime ha hbC hab
    · exact lemma_3_3_iii_isAntiCompleteBetween_same_first hGem hv hij_L hkℓ_L
        hij'.2.2.2 hkℓ'.2.2.2 hjℓ ha.1 hbC hab
  · have hi3 : 3 ≤ i := by
      by_contra hi2
      have hk1 : k = 1 := by omega
      have hi_eq2 : i = 2 := by omega
      subst hk1; subst hi_eq2
      exact hnbi (adj_v_of_mem_cellC hbC (by omega) (by omega) (by omega) (by omega))
    let s : ℕ := if k = 1 then 2 else 1
    have hs1 : 1 ≤ s := by dsimp [s]; split_ifs <;> omega
    have hs2 : s ≤ 2 := by dsimp [s]; split_ifs <;> omega
    have hsk : s ≠ k := by dsimp [s]; split_ifs <;> omega
    have hsi : s ≠ i := by omega
    have hs_le : s ≤ G.cliqueNum := le_trans hs2 (le_trans (by omega) hij'.2.2.1)
    have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij'.2.1 hij'.2.2.1)
    have hk_le : k ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hki hi_le)
    have hsa : G.Adj (v s) a :=
      (adj_v_of_mem_cellC ha.1 hs1 (by omega) hsi (by omega)).symm
    have hsb : G.Adj (v s) b :=
      (adj_v_of_mem_cellC hbC hs1 (by omega) hsk (by omega)).symm
    have hak : G.Adj a (v k) :=
      adj_v_of_mem_cellC ha.1 hkℓ'.1 (by omega) (ne_of_lt hki) (by omega)
    have emb : gemGraph ↪g G :=
      gemGraphEmbedding hsb hsa
        (hv.adj hs1 hs_le hkℓ'.1 hk_le hsk)
        (hv.adj hs1 hs_le hij'.1 hi_le hsi)
        hab.symm hak
        (hv.adj hkℓ'.1 hk_le hij'.1 hi_le (ne_of_lt hki))
        (not_adj_vi_of_mem_cellC hbC) hnbi (not_adj_vi_of_mem_cellC ha.1)
    exact hGem_emp.false emb

/-- The union $\bigcup_{(i, j) \in L'} C'_{i,j}$ of all non-isolated cell cores outside
$C_{1,2}$ (`p2p3gem_13.tex:279`). -/
def allCellCPrime (G : SimpleGraph V) (v : ℕ → V) : Set V :=
  ⋃ p ∈ indexSetLPrime G, cellCPrime G v p.1 p.2

private theorem exists_base_color_of_notMem_allCellCPrime [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hv : IsMaxCliqueEnum G v) {x : V}
    (hx12 : x ∉ cellC G v 1 2) (hx' : x ∉ allCellCPrime G v) :
    ∃ q : Fin G.cliqueNum,
      x ∈ insert (v (q.1 + 1)) (indepSetI G v (q.1 + 1)) ∨
        ∃ j : ℕ, (q.1 + 1, j) ∈ indexSetLPrime G ∧
          x ∈ cellC G v (q.1 + 1) j \ cellCPrime G v (q.1 + 1) j := by
  rcases mem_cliqueSet_or_indepSetI_or_cellC hv x with hxA | ⟨k, hk1, hk2, hxI⟩ |
    ⟨i, j, hij, hxC⟩
  · rw [mem_cliqueSet_iff] at hxA
    rcases hxA with ⟨k, ⟨hk1, hk2⟩, rfl⟩
    refine ⟨⟨k - 1, Nat.sub_lt_left_of_lt_add hk1 (by omega)⟩, Or.inl ?_⟩
    have hEq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hEq]
    exact Set.mem_insert (v k) _
  · refine ⟨⟨k - 1, Nat.sub_lt_left_of_lt_add hk1 (by omega)⟩, Or.inl ?_⟩
    have hEq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hEq]
    exact Set.mem_insert_of_mem (v k) hxI
  · have hij' := mem_indexSetL_iff.mp hij
    have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij'.2.1 hij'.2.2)
    have hj3 : 3 ≤ j := by
      by_contra hj2
      have hi1 : i = 1 := by omega
      have hj_eq2 : j = 2 := by omega
      subst hi1; subst hj_eq2
      exact hx12 hxC
    have hijP : (i, j) ∈ indexSetLPrime G :=
      mem_indexSetLPrime_iff.mpr ⟨hij'.1, hij'.2.1, hij'.2.2, hj3⟩
    have hx_not_C' : x ∉ cellCPrime G v i j := by
      intro hxC'
      apply hx'
      simp only [allCellCPrime, Set.mem_iUnion]
      exact ⟨(i, j), hijP, hxC'⟩
    refine ⟨⟨i - 1, Nat.sub_lt_left_of_lt_add hij'.1 (by omega)⟩, Or.inr ⟨j, ?_⟩⟩
    have hEq : i - 1 + 1 = i := Nat.sub_add_cancel hij'.1
    rw [hEq]
    exact ⟨hijP, hxC, hx_not_C'⟩

private def baseColor [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) (x : V) (hx12 : x ∉ cellC G v 1 2)
    (hx' : x ∉ allCellCPrime G v) : Fin G.cliqueNum :=
  (exists_base_color_of_notMem_allCellCPrime hv hx12 hx').choose

private theorem baseColor_spec [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) (x : V) (hx12 : x ∉ cellC G v 1 2)
    (hx' : x ∉ allCellCPrime G v) :
    x ∈ insert (v ((baseColor hv x hx12 hx').1 + 1))
        (indepSetI G v ((baseColor hv x hx12 hx').1 + 1)) ∨
      ∃ j : ℕ, ((baseColor hv x hx12 hx').1 + 1, j) ∈ indexSetLPrime G ∧
        x ∈ cellC G v ((baseColor hv x hx12 hx').1 + 1) j \
          cellCPrime G v ((baseColor hv x hx12 hx').1 + 1) j :=
  (exists_base_color_of_notMem_allCellCPrime hv hx12 hx').choose_spec

private theorem extend_coloring_compl_cellC_one_two [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {α : Type*} (ι : Fin G.cliqueNum → α) (hι : Function.Injective ι)
    (c' : (G.induce (allCellCPrime G v)).Coloring α)
    (hvalid : ∀ ⦃i j : ℕ⦄, (i, j) ∈ indexSetLPrime G →
      ∀ ⦃y : allCellCPrime G v⦄, y.1 ∈ cellCPrime G v i j →
      ∀ q : Fin G.cliqueNum, c' y = ι q → ¬ G.Adj y.1 (v (q.1 + 1))) :
    ∃ c : (G.induce ((cellC G v 1 2)ᶜ)).Coloring α,
      (∀ (x : ↥((cellC G v 1 2)ᶜ)) (hx : x.1 ∈ allCellCPrime G v), c x = c' ⟨x.1, hx⟩) ∧
      (∀ (x : ↥((cellC G v 1 2)ᶜ)), x.1 ∉ allCellCPrime G v → c x ∈ Set.range ι) := by
  classical
  have hGem : IsGemFree G := by
    rw [isGemFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  let f : ↥((cellC G v 1 2)ᶜ) → α := fun x ↦
    if hx' : x.1 ∈ allCellCPrime G v then
      c' ⟨x.1, hx'⟩
    else
      ι (baseColor hv x.1 x.2 hx')
  have hf_valid : ∀ ⦃x y : ↥((cellC G v 1 2)ᶜ)⦄, G.Adj x.1 y.1 → f x ≠ f y := by
    intro x y hxy hEq
    dsimp [f] at hEq
    split_ifs at hEq with hx' hy' hy'
    · exact @Coloring.valid _ (G.induce (allCellCPrime G v)) _ c'
        ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ hxy hEq
    · have hy_spec := baseColor_spec hv y.1 y.2 hy'
      have hxq := hx'
      simp only [allCellCPrime, Set.mem_iUnion] at hxq
      rcases hxq with ⟨⟨k, ℓ⟩, hkℓP, hxC'⟩
      have hnx_vq : ¬ G.Adj x.1 (v ((baseColor hv y.1 y.2 hy').1 + 1)) :=
        hvalid hkℓP hxC' (baseColor hv y.1 y.2 hy') hEq
      have hkℓ' := mem_indexSetLPrime_iff.mp hkℓP
      have hkℓ_L : (k, ℓ) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hkℓ'.1, hkℓ'.2.1, hkℓ'.2.2.1⟩
      have hxC : x.1 ∈ cellC G v k ℓ := cellCPrime_subset_cellC G v k ℓ hxC'
      rcases hy_spec with hyA | ⟨j, hqjP, hyB⟩
      · rcases Set.mem_insert_iff.mp hyA with hEq_y | hyI
        · exact hnx_vq (hEq_y ▸ hxy)
        · exact lemma_3_2_iii_not_adj_of_mem_indepSetI hGem hv hkℓ_L hkℓ'.2.2.2
            (by omega) (by omega) hxC hnx_vq hyI hxy
      · exact case_1_not_adj_sdiff_cellCPrime hG hv hqjP hkℓP hyB hxC' hnx_vq hxy.symm
    · have hx_spec := baseColor_spec hv x.1 x.2 hx'
      have hyq := hy'
      simp only [allCellCPrime, Set.mem_iUnion] at hyq
      rcases hyq with ⟨⟨k, ℓ⟩, hkℓP, hyC'⟩
      have hny_vq : ¬ G.Adj y.1 (v ((baseColor hv x.1 x.2 hx').1 + 1)) :=
        hvalid hkℓP hyC' (baseColor hv x.1 x.2 hx') hEq.symm
      have hkℓ' := mem_indexSetLPrime_iff.mp hkℓP
      have hkℓ_L : (k, ℓ) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hkℓ'.1, hkℓ'.2.1, hkℓ'.2.2.1⟩
      have hyC : y.1 ∈ cellC G v k ℓ := cellCPrime_subset_cellC G v k ℓ hyC'
      rcases hx_spec with hxA | ⟨j, hqjP, hxB⟩
      · rcases Set.mem_insert_iff.mp hxA with hEq_x | hxI
        · exact hny_vq (hEq_x ▸ hxy.symm)
        · exact lemma_3_2_iii_not_adj_of_mem_indepSetI hGem hv hkℓ_L hkℓ'.2.2.2
            (by omega) (by omega) hyC hny_vq hxI hxy.symm
      · exact case_1_not_adj_sdiff_cellCPrime hG hv hqjP hkℓP hxB hyC' hny_vq hxy
    · have hq_eq : baseColor hv x.1 x.2 hx' = baseColor hv y.1 y.2 hy' := hι hEq
      have hx_spec := baseColor_spec hv x.1 x.2 hx'
      have hy_spec := baseColor_spec hv y.1 y.2 hy'
      rw [← hq_eq] at hy_spec
      rcases hx_spec with hxA | ⟨j, hqjP, hxB⟩ <;> rcases hy_spec with hyA | ⟨ℓ, hqℓP, hyB⟩
      · exact isIndepSet_insert_v_indepSetI hv ((baseColor hv x.1 x.2 hx').1 + 1)
          hxA hyA hxy.ne hxy
      · have hqℓ' := mem_indexSetLPrime_iff.mp hqℓP
        have hqℓ_L : ((baseColor hv x.1 x.2 hx').1 + 1, ℓ) ∈ indexSetL G :=
          mem_indexSetL_iff.mpr ⟨hqℓ'.1, hqℓ'.2.1, hqℓ'.2.2.1⟩
        rcases Set.mem_insert_iff.mp hxA with hEq_x | hxI
        · exact not_adj_vi_of_mem_cellC hyB.1 (hEq_x ▸ hxy.symm)
        · exact lemma_3_2_iii_not_adj_of_mem_indepSetI hGem hv hqℓ_L hqℓ'.2.2.2
            (by omega) (by omega) hyB.1 (not_adj_vi_of_mem_cellC hyB.1) hxI hxy.symm
      · have hqj' := mem_indexSetLPrime_iff.mp hqjP
        have hqj_L : ((baseColor hv x.1 x.2 hx').1 + 1, j) ∈ indexSetL G :=
          mem_indexSetL_iff.mpr ⟨hqj'.1, hqj'.2.1, hqj'.2.2.1⟩
        rcases Set.mem_insert_iff.mp hyA with hEq_y | hyI
        · exact not_adj_vi_of_mem_cellC hxB.1 (hEq_y ▸ hxy)
        · exact lemma_3_2_iii_not_adj_of_mem_indepSetI hGem hv hqj_L hqj'.2.2.2
            (by omega) (by omega) hxB.1 (not_adj_vi_of_mem_cellC hxB.1) hyI hxy
      · by_cases hjℓ : j = ℓ
        · subst hjℓ
          exact not_adj_of_mem_cellC_sdiff_cellCPrime hxB hyB.1 hxy
        · have hqj' := mem_indexSetLPrime_iff.mp hqjP
          have hqℓ' := mem_indexSetLPrime_iff.mp hqℓP
          have hqj_L : ((baseColor hv x.1 x.2 hx').1 + 1, j) ∈ indexSetL G :=
            mem_indexSetL_iff.mpr ⟨hqj'.1, hqj'.2.1, hqj'.2.2.1⟩
          have hqℓ_L : ((baseColor hv x.1 x.2 hx').1 + 1, ℓ) ∈ indexSetL G :=
            mem_indexSetL_iff.mpr ⟨hqℓ'.1, hqℓ'.2.1, hqℓ'.2.2.1⟩
          exact lemma_3_3_iii_isAntiCompleteBetween_same_first hGem hv hqj_L hqℓ_L
            hqj'.2.2.2 hqℓ'.2.2.2 hjℓ hxB.1 hyB.1 hxy
  refine ⟨Coloring.mk f (fun {x y} hxy ↦ hf_valid hxy),
    fun x hx ↦ by change f x = c' ⟨x.1, hx⟩; dsimp [f]; split_ifs; rfl,
    fun x hx ↦ by change f x ∈ Set.range ι; dsimp [f]; split_ifs; exact Set.mem_range_self _⟩

/-! ### 3. Case 1: $C_{r,s} \neq \emptyset$ for Some $3 \le r < s \le \omega(G)$ -/

private theorem case_1_not_adj_cellCPrime_of_lexLt {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {r s : ℕ} (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r) (hrs_ne : (cellC G v r s).Nonempty)
    {i j k ℓ q : ℕ} (hij : (i, j) ∈ indexSetLPrime G) (hkℓ : (k, ℓ) ∈ indexSetLPrime G)
    (hlt : lexLt (i, j) (k, ℓ))
    (hq1 : 1 ≤ q) (hq2 : q ≤ G.cliqueNum)
    {a b : V} (ha : a ∈ cellCPrime G v i j) (hb : b ∈ cellCPrime G v k ℓ)
    (hnaq : ¬ G.Adj a (v q)) (hnbq : ¬ G.Adj b (v q)) :
    ¬ G.Adj a b := by
  intro hab
  have hGem_emp : IsEmpty (gemGraph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hij' := mem_indexSetLPrime_iff.mp hij
  have hkℓ' := mem_indexSetLPrime_iff.mp hkℓ
  have hij_L : (i, j) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hij'.1, hij'.2.1, hij'.2.2.1⟩
  have hkℓ_L : (k, ℓ) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hkℓ'.1, hkℓ'.2.1, hkℓ'.2.2.1⟩
  have haC : a ∈ cellC G v i j := cellCPrime_subset_cellC G v i j ha
  have hbC : b ∈ cellC G v k ℓ := cellCPrime_subset_cellC G v k ℓ hb
  have hik : i < k := by
    rcases (lexLt_iff.mp hlt) with hik | ⟨rfl, hjℓ⟩
    · exact hik
    · have hempty := (lemma_3_3_iv_cellC_eq_empty_of_lt hG hv hij_L hij'.2.2.2 ⟨a, ha⟩ hjℓ).1
      rw [hempty] at hbC
      exact False.elim hbC
  have hbi : G.Adj b (v i) :=
    adj_v_of_mem_cellC hbC hij'.1 (by omega) (ne_of_lt hik) (by omega)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij'.2.1 hij'.2.2.1)
  have hqi : i ≠ q := fun h ↦ hnbq (h ▸ hbi)
  by_cases hk3 : 3 ≤ k
  · let t : ℕ := if i = 1 then 2 else 1
    have ht1 : 1 ≤ t := by dsimp [t]; split_ifs <;> omega
    have ht2 : t ≤ 2 := by dsimp [t]; split_ifs <;> omega
    have hti : t ≠ i := by dsimp [t]; split_ifs <;> omega
    have ht_le : t ≤ G.cliqueNum := le_trans ht2 (le_trans (by omega) hij'.2.2.1)
    have hta : G.Adj (v t) a :=
      (adj_v_of_mem_cellC haC ht1 (by omega) hti (by omega)).symm
    have htb : G.Adj (v t) b :=
      (adj_v_of_mem_cellC hbC ht1 (by omega) (by omega) (by omega)).symm
    have htq : t ≠ q := fun h ↦ hnaq (h ▸ hta.symm)
    have emb : gemGraph ↪g G :=
      gemGraphEmbedding hta htb
        (hv.adj ht1 ht_le hij'.1 hi_le hti)
        (hv.adj ht1 ht_le hq1 hq2 htq)
        hab hbi (hv.adj hij'.1 hi_le hq1 hq2 hqi)
        (not_adj_vi_of_mem_cellC haC) hnaq hnbq
    exact hGem_emp.false emb
  · have hi1 : i = 1 := by omega
    have hk2 : k = 2 := by omega
    subst hi1; subst hk2
    have har : G.Adj (v r) a :=
      (claim_1_adj_vr_vs_of_mem_cellCPrime_one hG hv hij_L hij'.2.2.2 hrs hr3 hrs_ne ha).1.symm
    have hbr : G.Adj (v r) b :=
      (claim_1_adj_vr_vs_of_mem_cellCPrime_two hG hv hkℓ_L hkℓ'.2.2.2 hrs hr3 hrs_ne hb).1.symm
    have hrs' := mem_indexSetL_iff.mp hrs
    have hr_le : r ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hrs'.2.1 hrs'.2.2)
    have hrq : r ≠ q := fun h ↦ hnaq (h ▸ har.symm)
    have emb : gemGraph ↪g G :=
      gemGraphEmbedding har hbr
        (hv.adj hrs'.1 hr_le (by omega) hi_le (by omega))
        (hv.adj hrs'.1 hr_le hq1 hq2 hrq)
        hab hbi (hv.adj (by omega) hi_le hq1 hq2 hqi)
        (not_adj_vi_of_mem_cellC haC) hnaq hnbq
    exact hGem_emp.false emb

/-- **Case 1 conflict lemma** (`p2p3gem_13.tex:307-313`):
In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$ with $C_{r,s} \neq \emptyset$ for some
$(r, s) \in L$ with $r \ge 3$, if $(i, j) \neq (k, \ell)$ in $L'$, $a \in C'_{i,j}$,
$b \in C'_{k,\ell}$, and $a v_q, b v_q \notin E(G)$ for some $1 \le q \le \omega(G)$, then
$a b \notin E(G)$. -/
theorem case_1_not_adj_cellCPrime_of_same_color {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {r s : ℕ} (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r) (hrs_ne : (cellC G v r s).Nonempty)
    {i j k ℓ q : ℕ} (hij : (i, j) ∈ indexSetLPrime G) (hkℓ : (k, ℓ) ∈ indexSetLPrime G)
    (hne : (i, j) ≠ (k, ℓ))
    (hq1 : 1 ≤ q) (hq2 : q ≤ G.cliqueNum)
    {a b : V} (ha : a ∈ cellCPrime G v i j) (hb : b ∈ cellCPrime G v k ℓ)
    (hnaq : ¬ G.Adj a (v q)) (hnbq : ¬ G.Adj b (v q)) :
    ¬ G.Adj a b := by
  rcases lexLt_trichotomy (i, j) (k, ℓ) with hlt | hEq | hgt
  · exact case_1_not_adj_cellCPrime_of_lexLt hG hv hrs hr3 hrs_ne hij hkℓ hlt
      hq1 hq2 ha hb hnaq hnbq
  · exact False.elim (hne hEq)
  · exact fun hab ↦ case_1_not_adj_cellCPrime_of_lexLt hG hv hrs hr3 hrs_ne hkℓ hij hgt
      hq1 hq2 hb ha hnbq hnaq hab.symm

private def cellDFinset (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) :
    Finset (Fin G.cliqueNum) :=
  @Finset.filter _ (fun q : Fin G.cliqueNum ↦
    ∀ s ∈ cellCPrime G v i j, ¬ G.Adj s (v (q.1 + 1)))
    (Classical.decPred _) Finset.univ

private theorem mem_cellDFinset_iff {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ}
    {q : Fin G.cliqueNum} :
    q ∈ cellDFinset G v i j ↔ ∀ s ∈ cellCPrime G v i j, ¬ G.Adj s (v (q.1 + 1)) := by
  simp [cellDFinset]

private theorem natCard_cellD_le_card_cellDFinset [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (i j : ℕ) :
    Nat.card ↥(cellD G v i j) ≤ (cellDFinset G v i j).card := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have hsub : (cellD G v i j).toFinset ⊆ (cellDFinset G v i j).image (fun q ↦ v (q.1 + 1)) := by
    intro x hx
    rw [Set.mem_toFinset, mem_cellD_iff] at hx
    rcases hx with ⟨hxA, hx_not_adj⟩
    rw [mem_cliqueSet_iff] at hxA
    rcases hxA with ⟨k, ⟨hk1, hk2⟩, rfl⟩
    rw [Finset.mem_image]
    refine ⟨⟨k - 1, Nat.sub_lt_left_of_lt_add hk1 (by omega)⟩, ?_, ?_⟩
    · rw [mem_cellDFinset_iff]
      have hEq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      rw [hEq]
      exact hx_not_adj
    · dsimp
      rw [Nat.sub_add_cancel hk1]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem exists_coloring_cellCPrime_into_finset [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {i j : ℕ} (hij : (i, j) ∈ indexSetLPrime G)
    {α : Type*} (C : Finset α)
    (hcard : (G.induce (cellCPrime G v i j)).cliqueNum ≤ C.card) :
    ∃ c : (G.induce (cellCPrime G v i j)).Coloring α,
      ∀ x : cellCPrime G v i j, c x ∈ C := by
  have hij' := mem_indexSetLPrime_iff.mp hij
  have hij_L : (i, j) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hij'.1, hij'.2.1, hij'.2.2.1⟩
  have hP3 : IsP3UnionP2Free G := by
    rw [isP3UnionP2Free_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have hcol : (G.induce (cellCPrime G v i j)).Colorable C.card :=
    (fact_2_1_i_colorable_cellCPrime_cliqueNum_induce hP3 hv hij_L).mono hcard
  obtain ⟨c₀⟩ := hcol
  let e : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let c : (G.induce (cellCPrime G v i j)).Coloring α :=
    Coloring.mk (fun x ↦ (e (c₀ x)).1) (fun {x y} hxy hEq ↦
      c₀.valid hxy (e.injective (Subtype.ext hEq)))
  exact ⟨c, fun x ↦ (e (c₀ x)).2⟩

/-- **Case 1 of Theorem 3.4** (`p2p3gem_13.tex:303-325`), coloring $V(G) \setminus C_{1,2}$:
If $C_{r,s} \neq \emptyset$ for some $(r, s) \in L$ with $r \ge 3$, then
$\langle V(G) \setminus C_{1,2} \rangle$ is $\omega(G)$-colorable. -/
theorem case_1_colorable_compl_cellC_one_two [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {r s : ℕ} (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r) (hrs_ne : (cellC G v r s).Nonempty) :
    (G.induce ((cellC G v 1 2)ᶜ)).Colorable G.cliqueNum := by
  classical
  have hrs' := mem_indexSetL_iff.mp hrs
  have hω_pos : 0 < G.cliqueNum := by omega
  have hcell_pair : ∀ x : allCellCPrime G v,
      ∃ p : ℕ × ℕ, p ∈ indexSetLPrime G ∧ x.1 ∈ cellCPrime G v p.1 p.2 := by
    intro x
    have hx := x.2
    simp only [allCellCPrime, Set.mem_iUnion] at hx
    rcases hx with ⟨p, hp, hxC'⟩
    exact ⟨p, hp, hxC'⟩
  let pOf : allCellCPrime G v → ℕ × ℕ := fun x ↦ (hcell_pair x).choose
  have hpOf_mem : ∀ x, pOf x ∈ indexSetLPrime G := fun x ↦ (hcell_pair x).choose_spec.1
  have hpOf_cell : ∀ x, x.1 ∈ cellCPrime G v (pOf x).1 (pOf x).2 :=
    fun x ↦ (hcell_pair x).choose_spec.2
  have hex_cCell : ∀ p : ℕ × ℕ,
      ∃ c : V → Fin G.cliqueNum,
        (p ∈ indexSetLPrime G →
          ∀ ⦃x y : V⦄, x ∈ cellCPrime G v p.1 p.2 → y ∈ cellCPrime G v p.1 p.2 →
            G.Adj x y → c x ≠ c y) ∧
        (p ∈ indexSetLPrime G →
          ∀ x ∈ cellCPrime G v p.1 p.2, ¬ G.Adj x (v ((c x).1 + 1))) := by
    intro p
    by_cases hp : p ∈ indexSetLPrime G
    · have hp' := mem_indexSetLPrime_iff.mp hp
      have hp_L : (p.1, p.2) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hp'.1, hp'.2.1, hp'.2.2.1⟩
      have hle : (G.induce (cellCPrime G v p.1 p.2)).cliqueNum ≤
          (cellDFinset G v p.1 p.2).card :=
        (lemma_3_3_ii_cliqueNum_cellCPrime_le hG hv hp_L hp'.2.2.2).trans
          (natCard_cellD_le_card_cellDFinset p.1 p.2)
      obtain ⟨c₀, hc₀⟩ :=
        exists_coloring_cellCPrime_into_finset hG hv hp (cellDFinset G v p.1 p.2) hle
      let c : V → Fin G.cliqueNum := fun x ↦
        if hx : x ∈ cellCPrime G v p.1 p.2 then c₀ ⟨x, hx⟩ else ⟨0, hω_pos⟩
      refine ⟨c, fun _ x y hx hy hxy hEq ↦ ?_, fun _ x hx ↦ ?_⟩
      · dsimp [c] at hEq
        split_ifs at hEq
        exact @Coloring.valid _ (G.induce (cellCPrime G v p.1 p.2)) _ c₀
          ⟨x, hx⟩ ⟨y, hy⟩ hxy hEq
      · dsimp [c]
        split_ifs
        exact (mem_cellDFinset_iff.mp (hc₀ ⟨x, hx⟩)) x hx
    · exact ⟨fun _ ↦ ⟨0, hω_pos⟩, fun h ↦ False.elim (hp h), fun h ↦ False.elim (hp h)⟩
  let cCell : ℕ × ℕ → V → Fin G.cliqueNum := fun p ↦ (hex_cCell p).choose
  have hcCell_valid : ∀ (p : ℕ × ℕ), p ∈ indexSetLPrime G →
      ∀ ⦃x y : V⦄, x ∈ cellCPrime G v p.1 p.2 → y ∈ cellCPrime G v p.1 p.2 →
        G.Adj x y → cCell p x ≠ cCell p y :=
    fun p ↦ (hex_cCell p).choose_spec.1
  have hcCell_not_adj : ∀ (p : ℕ × ℕ), p ∈ indexSetLPrime G →
      ∀ x ∈ cellCPrime G v p.1 p.2, ¬ G.Adj x (v ((cCell p x).1 + 1)) :=
    fun p ↦ (hex_cCell p).choose_spec.2
  let f' : allCellCPrime G v → Fin G.cliqueNum :=
    fun x ↦ cCell (pOf x) x.1
  have hf'_valid : ∀ {x y : allCellCPrime G v}, G.Adj x.1 y.1 → f' x ≠ f' y := by
    intro x y hxy hEq
    by_cases hpEq : pOf x = pOf y
    · have hy_cell : y.1 ∈ cellCPrime G v (pOf x).1 (pOf x).2 := hpEq ▸ hpOf_cell y
      have hEq' : cCell (pOf x) x.1 = cCell (pOf x) y.1 := by
        change cCell (pOf x) x.1 = cCell (pOf y) y.1 at hEq
        rwa [← hpEq] at hEq
      exact hcCell_valid (pOf x) (hpOf_mem x) (hpOf_cell x) hy_cell hxy hEq'
    · let q := f' x
      have hnx : ¬ G.Adj x.1 (v (q.1 + 1)) :=
        hcCell_not_adj (pOf x) (hpOf_mem x) x.1 (hpOf_cell x)
      have hny : ¬ G.Adj y.1 (v (q.1 + 1)) := by
        change ¬ G.Adj y.1 (v ((f' x).1 + 1))
        rw [hEq]
        exact hcCell_not_adj (pOf y) (hpOf_mem y) y.1 (hpOf_cell y)
      exact case_1_not_adj_cellCPrime_of_same_color hG hv hrs hr3 hrs_ne
        (hpOf_mem x) (hpOf_mem y) hpEq
        (by omega) (by omega) (hpOf_cell x) (hpOf_cell y) hnx hny hxy
  let c' : (G.induce (allCellCPrime G v)).Coloring (Fin G.cliqueNum) :=
    Coloring.mk f' (fun {x y} hxy ↦ hf'_valid hxy)
  obtain ⟨c, _, _⟩ := extend_coloring_compl_cellC_one_two hG hv id Function.injective_id c'
    (fun i j hij y hy q hEq ↦ by
      have hnx := hcCell_not_adj (pOf y) (hpOf_mem y) y.1 (hpOf_cell y)
      change ¬ G.Adj y.1 (v ((c' y).1 + 1)) at hnx
      rwa [hEq] at hnx)
  exact ⟨c⟩

/-- **Case 1 of Theorem 3.4** (`p2p3gem_13.tex:303-325`):
If $C_{r,s} \neq \emptyset$ for some $(r, s) \in L$ with $r \ge 3$, then $G$ is
$2\omega(G)$-colorable. -/
theorem case_1_colorable_two_mul_cliqueNum [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {r s : ℕ} (hrs : (r, s) ∈ indexSetL G) (hr3 : 3 ≤ r) (hrs_ne : (cellC G v r s).Nonempty) :
    G.Colorable (2 * G.cliqueNum) := by
  have hrs' := mem_indexSetL_iff.mp hrs
  have h12L : (1, 2) ∈ indexSetL G :=
    mem_indexSetL_iff.mpr ⟨by omega, by omega, by omega⟩
  have hP3 : IsP3UnionP2Free G := by
    rw [isP3UnionP2Free_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have hcol1 : (G.induce ((cellC G v 1 2)ᶜ)).Colorable G.cliqueNum :=
    case_1_colorable_compl_cellC_one_two hG hv hrs hr3 hrs_ne
  have hcol2 : (G.induce (cellC G v 1 2)).Colorable G.cliqueNum :=
    fact_2_1_i_colorable_cliqueNum hP3 hv h12L
  have htot := colorable_of_union_induce (fun x ↦ (em (x ∈ cellC G v 1 2)).symm) hcol1 hcol2
  exact htot.mono (by omega)

/-! ### 4. Case 2: $C_{r,s} = \emptyset$ for Every $3 \le r < s \le \omega(G)$ -/

/-- **Case 2 neighborhood disjointness** (`p2p3gem_13.tex:338-342`):
For $(1, j), (2, \ell) \in L'$, if $D_{1,j} \cap D_{2,\ell} \neq \emptyset$, then
$N_A(C'_{1,j}) \cap N_A(C'_{2,\ell}) = \emptyset$. -/
theorem case_2_disjoint_cliqueNeighbors_of_inter_cellD_nonempty {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j ℓ : ℕ} (h1j : (1, j) ∈ indexSetLPrime G) (h2ℓ : (2, ℓ) ∈ indexSetLPrime G)
    (hD : (cellD G v 1 j ∩ cellD G v 2 ℓ).Nonempty) :
    Disjoint (cliqueNeighbors G v (cellCPrime G v 1 j))
      (cliqueNeighbors G v (cellCPrime G v 2 ℓ)) := by
  rw [Set.disjoint_left]
  intro vx hvx1 hvx2
  have hGem_emp : IsEmpty (gemGraph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have h1j' := mem_indexSetLPrime_iff.mp h1j
  have h2ℓ' := mem_indexSetLPrime_iff.mp h2ℓ
  rw [mem_cliqueNeighbors_iff] at hvx1 hvx2
  rcases hvx1 with ⟨hvxA, a, ha, havx⟩
  rcases hvx2 with ⟨_, b, hb, hbvx⟩
  obtain ⟨vy, hvy1, hvy2⟩ := hD
  rw [mem_cellD_iff] at hvy1 hvy2
  have hnavy : ¬ G.Adj a vy := hvy1.2 a ha
  have hnbvy : ¬ G.Adj b vy := hvy2.2 b hb
  have haC : a ∈ cellC G v 1 j := cellCPrime_subset_cellC G v 1 j ha
  have hbC : b ∈ cellC G v 2 ℓ := cellCPrime_subset_cellC G v 2 ℓ hb
  have ha2 : G.Adj a (v 2) :=
    adj_v_of_mem_cellC haC (by omega) (by omega) (by omega) (by omega)
  have hb1 : G.Adj b (v 1) :=
    adj_v_of_mem_cellC hbC (by omega) (by omega) (by omega) (by omega)
  have hv1A : v 1 ∈ cliqueSet G v := v_mem_cliqueSet v (by omega) (by omega)
  have hv2A : v 2 ∈ cliqueSet G v := v_mem_cliqueSet v (by omega) (by omega)
  have hvx_v1 : G.Adj vx (v 1) := hv.isClique_cliqueSet hvxA hv1A
    (fun h ↦ not_adj_vi_of_mem_cellC haC (h ▸ havx))
  have hvx_v2 : G.Adj vx (v 2) := hv.isClique_cliqueSet hvxA hv2A
    (fun h ↦ not_adj_vi_of_mem_cellC hbC (h ▸ hbvx))
  have hvx_vy : G.Adj vx vy := hv.isClique_cliqueSet hvxA hvy1.1
    (fun h ↦ hnavy (h ▸ havx))
  have hv2_v1 : G.Adj (v 2) (v 1) := hv.adj (by omega) (by omega) (by omega) (by omega) (by omega)
  have hv1_vy : G.Adj (v 1) vy := hv.isClique_cliqueSet hv1A hvy1.1
    (fun h ↦ hnbvy (h ▸ hb1))
  by_cases hab : G.Adj a b
  · have emb : gemGraph ↪g G :=
      gemGraphEmbedding havx.symm hbvx.symm hvx_v1 hvx_vy
        hab hb1 hv1_vy
        (not_adj_vi_of_mem_cellC haC) hnavy hnbvy
    exact hGem_emp.false emb
  · have emb : gemGraph ↪g G :=
      gemGraphEmbedding havx.symm hvx_v2 hvx_v1 hbvx.symm
        ha2 hv2_v1 hb1.symm
        (not_adj_vi_of_mem_cellC haC) hab (fun h ↦ not_adj_vi_of_mem_cellC hbC h.symm)
    exact hGem_emp.false emb

/-- **Case 2.1 completeness** (`p2p3gem_13.tex:347-352`):
For $(1, j), (2, \ell) \in L'$, if $|D_{1,j} \cap D_{2,\ell}| \ge 2$, then
$[C'_{1,j}, C'_{2,\ell}]$ is complete. -/
theorem case_2_1_isCompleteBetween_cellCPrime [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j ℓ : ℕ} (h1j : (1, j) ∈ indexSetLPrime G) (h2ℓ : (2, ℓ) ∈ indexSetLPrime G)
    (hcard : 2 ≤ Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ)) :
    G.IsCompleteBetween (cellCPrime G v 1 j) (cellCPrime G v 2 ℓ) := by
  classical
  cases nonempty_fintype V
  intro a ha b hb
  by_contra hnab
  have hP3 : IsEmpty (p3UnionP2Graph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have h1j' := mem_indexSetLPrime_iff.mp h1j
  have h2ℓ' := mem_indexSetLPrime_iff.mp h2ℓ
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨⟨vx, hvx1, hvx2⟩, ⟨vy, hvy1, hvy2⟩, hxy_ne⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ))
  have hvx_ne_vy : vx ≠ vy := fun h ↦ hxy_ne (Subtype.ext h)
  rw [mem_cellD_iff] at hvx1 hvx2 hvy1 hvy2
  have hvx_vy : G.Adj vx vy := hv.isClique_cliqueSet hvx1.1 hvy1.1 hvx_ne_vy
  obtain ⟨c, hc, hac⟩ := exists_mem_cellCPrime_adj_of_mem_cellCPrime ha
  have haC : a ∈ cellC G v 1 j := cellCPrime_subset_cellC G v 1 j ha
  have hcC : c ∈ cellC G v 1 j := cellCPrime_subset_cellC G v 1 j hc
  have hbC : b ∈ cellC G v 2 ℓ := cellCPrime_subset_cellC G v 2 ℓ hb
  by_cases hbc : G.Adj b c
  · have ha_ne_b : a ≠ b := fun h ↦
      Set.disjoint_left.mp (disjoint_cellC v (by simp : (1, j) ≠ (2, ℓ))) haC (h ▸ hbC)
    have emb : p3UnionP2Graph ↪g G :=
      p3UnionP2GraphEmbedding hac hbc.symm ha_ne_b hnab hvx_vy
        (hvx1.2 a ha) (hvy1.2 a ha)
        (hvx1.2 c hc) (hvy1.2 c hc)
        (hvx2.2 b hb) (hvy2.2 b hb)
    exact hP3.false emb
  · have hb1 : G.Adj b (v 1) :=
      adj_v_of_mem_cellC hbC (by omega) (by omega) (by omega) (by omega)
    have hv1A : v 1 ∈ cliqueSet G v := v_mem_cliqueSet v (by omega) (by omega)
    have hv1_vx : G.Adj (v 1) vx := hv.isClique_cliqueSet hv1A hvx1.1
      (fun h ↦ hvx2.2 b hb (h ▸ hb1))
    have hb_ne_vx : b ≠ vx := fun h ↦ notMem_cliqueSet_of_mem_cellC hbC (h ▸ hvx1.1)
    have emb : p3UnionP2Graph ↪g G :=
      p3UnionP2GraphEmbedding hb1 hv1_vx hb_ne_vx (hvx2.2 b hb) hac
        (fun h ↦ hnab h.symm) hbc
        (fun h ↦ not_adj_vi_of_mem_cellC haC h.symm)
        (fun h ↦ not_adj_vi_of_mem_cellC hcC h.symm)
        (fun h ↦ hvx1.2 a ha h.symm)
        (fun h ↦ hvx1.2 c hc h.symm)
    exact hP3.false emb

/-- **Case 2.1 clique sum bound** (`p2p3gem_13.tex:354-355`):
When $[C'_{1,j}, C'_{2,\ell}]$ is complete,
$\omega(\langle C'_{1,j} \rangle) + \omega(\langle C'_{2,\ell} \rangle) \le \omega(G)$. -/
theorem case_2_1_cliqueNum_add_cliqueNum_le [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    {j ℓ : ℕ} (hcomp : G.IsCompleteBetween (cellCPrime G v 1 j) (cellCPrime G v 2 ℓ)) :
    (G.induce (cellCPrime G v 1 j)).cliqueNum +
      (G.induce (cellCPrime G v 2 ℓ)).cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨K₁, hK₁⟩ := (G.induce (cellCPrime G v 1 j)).exists_isNClique_cliqueNum
  obtain ⟨K₂, hK₂⟩ := (G.induce (cellCPrime G v 2 ℓ)).exists_isNClique_cliqueNum
  let S₁ : Finset V := K₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let S₂ : Finset V := K₂.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨a, _, rfl⟩
    rcases hx₂ with ⟨b, _, hEq⟩
    dsimp at hEq
    exact Set.disjoint_left.mp (disjoint_cellC v (by simp : (1, j) ≠ (2, ℓ)))
      (cellCPrime_subset_cellC G v 1 j a.2)
      (hEq ▸ cellCPrime_subset_cellC G v 2 ℓ b.2)
  have hcl : G.IsClique ((S₁ ∪ S₂ : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [S₁, S₂, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hK₁.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
    · exact hcomp a.2 b.2
    · exact (hcomp b.2 a.2).symm
    · exact hK₂.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
  have hle := hcl.card_le_cliqueNum
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    hK₁.2, hK₂.2] at hle
  exact hle

private theorem exists_disjoint_subsets_of_add_le_card_union {α : Type*} [DecidableEq α]
    {D₁ D₂ : Finset α} {ω₁ ω₂ : ℕ}
    (h₁ : ω₁ ≤ D₁.card) (h₂ : ω₂ ≤ D₂.card) (hsum : ω₁ + ω₂ ≤ (D₁ ∪ D₂).card) :
    ∃ C₁ C₂ : Finset α, C₁ ⊆ D₁ ∧ C₂ ⊆ D₂ ∧ C₁.card = ω₁ ∧ C₂.card = ω₂ ∧ Disjoint C₁ C₂ := by
  have hD₁_split : (D₁ \ D₂).card + (D₁ ∩ D₂).card = D₁.card :=
    Finset.card_sdiff_add_card_inter D₁ D₂
  have hunion_split : (D₁ \ D₂).card + D₂.card = (D₁ ∪ D₂).card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  by_cases hle : ω₁ ≤ (D₁ \ D₂).card
  · obtain ⟨C₁, hC₁_sub, hC₁_card⟩ := Finset.exists_subset_card_eq hle
    obtain ⟨C₂, hC₂_sub, hC₂_card⟩ := Finset.exists_subset_card_eq h₂
    exact ⟨C₁, C₂, hC₁_sub.trans Finset.sdiff_subset, hC₂_sub, hC₁_card, hC₂_card,
      Finset.disjoint_of_subset_left hC₁_sub
        (Finset.disjoint_of_subset_right hC₂_sub Finset.sdiff_disjoint)⟩
  · have hA : ω₁ - (D₁ \ D₂).card ≤ (D₁ ∩ D₂).card := by omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hA
    let C₁ : Finset α := (D₁ \ D₂) ∪ A
    have hdisj_A : Disjoint (D₁ \ D₂) A :=
      Finset.disjoint_of_subset_right hA_sub (Finset.disjoint_sdiff_inter D₁ D₂)
    have hC₁_sub : C₁ ⊆ D₁ :=
      Finset.union_subset Finset.sdiff_subset (hA_sub.trans Finset.inter_subset_left)
    have hC₁_card : C₁.card = ω₁ := by
      rw [Finset.card_union_of_disjoint hdisj_A, hA_card]
      omega
    have hA_sub_D₂ : A ⊆ D₂ := hA_sub.trans Finset.inter_subset_right
    have hD₂_sdiff_card : (D₂ \ A).card + A.card = D₂.card :=
      Finset.card_sdiff_add_card_eq_card hA_sub_D₂
    have hω₂_le : ω₂ ≤ (D₂ \ A).card := by omega
    obtain ⟨C₂, hC₂_sub, hC₂_card⟩ := Finset.exists_subset_card_eq hω₂_le
    refine ⟨C₁, C₂, hC₁_sub, hC₂_sub.trans Finset.sdiff_subset, hC₁_card, hC₂_card, ?_⟩
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_right (hC₂_sub.trans Finset.sdiff_subset)
      Finset.sdiff_disjoint,
      Finset.disjoint_of_subset_right hC₂_sub Finset.disjoint_sdiff⟩

private theorem allCellCPrime_subset_union_two {G : SimpleGraph V} {v : ℕ → V}
    (hcase2 : ∀ ⦃r s : ℕ⦄, (r, s) ∈ indexSetL G → 3 ≤ r → cellC G v r s = ∅)
    {j ℓ : ℕ}
    (hj_max : ∀ p : ℕ, (1, p) ∈ indexSetLPrime G → p ≠ j → cellCPrime G v 1 p = ∅)
    (hℓ_max : ∀ q : ℕ, (2, q) ∈ indexSetLPrime G → q ≠ ℓ → cellCPrime G v 2 q = ∅) :
    allCellCPrime G v ⊆ cellCPrime G v 1 j ∪ cellCPrime G v 2 ℓ := by
  intro x hx
  simp only [allCellCPrime, Set.mem_iUnion] at hx
  rcases hx with ⟨⟨i, p⟩, hipP, hxC'⟩
  have hip' := mem_indexSetLPrime_iff.mp hipP
  have hip_L : (i, p) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hip'.1, hip'.2.1, hip'.2.2.1⟩
  by_cases hi3 : 3 ≤ i
  · have hempty := hcase2 hip_L hi3
    have hxC := cellCPrime_subset_cellC G v i p hxC'
    rw [hempty] at hxC
    exact False.elim hxC
  · have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl
    · by_cases hpj : p = j
      · subst hpj; exact Or.inl hxC'
      · rw [hj_max p hipP hpj] at hxC'; exact False.elim hxC'
    · by_cases hpℓ : p = ℓ
      · subst hpℓ; exact Or.inr hxC'
      · rw [hℓ_max p hipP hpℓ] at hxC'; exact False.elim hxC'

private theorem exists_unique_row_index {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    (hω3 : 3 ≤ G.cliqueNum) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    ∃ j : ℕ, (i, j) ∈ indexSetLPrime G ∧
      ∀ p : ℕ, (i, p) ∈ indexSetLPrime G → p ≠ j → cellCPrime G v i p = ∅ := by
  classical
  by_cases hex : ∃ j : ℕ, (i, j) ∈ indexSetLPrime G ∧ (cellCPrime G v i j).Nonempty
  · obtain ⟨j, hijP, hne_j⟩ := hex
    refine ⟨j, hijP, fun p hipP hpj ↦ ?_⟩
    have hij' := mem_indexSetLPrime_iff.mp hijP
    have hip' := mem_indexSetLPrime_iff.mp hipP
    have hij_L : (i, j) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hij'.1, hij'.2.1, hij'.2.2.1⟩
    have hip_L : (i, p) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨hip'.1, hip'.2.1, hip'.2.2.1⟩
    rcases lt_or_gt_of_ne hpj with hp_lt_j | hj_lt_p
    · exact lemma_3_3_iv_cellCPrime_eq_empty_of_lt hG hv hip_L hip'.2.2.2 hne_j hp_lt_j
    · have hempty := (lemma_3_3_iv_cellC_eq_empty_of_lt hG hv hij_L hij'.2.2.2 hne_j hj_lt_p).1
      exact Set.eq_empty_of_subset (cellCPrime_subset_cellC G v i p) hempty
  · push Not at hex
    refine ⟨3, mem_indexSetLPrime_iff.mpr ⟨hi1, by omega, hω3, by omega⟩, fun p hipP _ ↦ ?_⟩
    exact hex p hipP

private theorem colorable_compl_of_disjoint_finsets [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j ℓ : ℕ} (h1j : (1, j) ∈ indexSetLPrime G) (h2ℓ : (2, ℓ) ∈ indexSetLPrime G)
    (hsub : allCellCPrime G v ⊆ cellCPrime G v 1 j ∪ cellCPrime G v 2 ℓ)
    (C₁ C₂ : Finset (Fin G.cliqueNum)) (hdisj : Disjoint C₁ C₂)
    (hC₁_card : (G.induce (cellCPrime G v 1 j)).cliqueNum ≤ C₁.card)
    (hC₂_card : (G.induce (cellCPrime G v 2 ℓ)).cliqueNum ≤ C₂.card)
    (hC₁_valid : C₁ ⊆ cellDFinset G v 1 j)
    (hC₂_valid : C₂ ⊆ cellDFinset G v 2 ℓ) :
    (G.induce ((cellC G v 1 2)ᶜ)).Colorable G.cliqueNum := by
  classical
  obtain ⟨c₁, hc₁⟩ := exists_coloring_cellCPrime_into_finset hG hv h1j C₁ hC₁_card
  obtain ⟨c₂, hc₂⟩ := exists_coloring_cellCPrime_into_finset hG hv h2ℓ C₂ hC₂_card
  let f' : allCellCPrime G v → Fin G.cliqueNum := fun x ↦
    if hx1 : x.1 ∈ cellCPrime G v 1 j then
      c₁ ⟨x.1, hx1⟩
    else
      c₂ ⟨x.1, (hsub x.2).resolve_left hx1⟩
  have hf'_valid : ∀ {x y : allCellCPrime G v}, G.Adj x.1 y.1 → f' x ≠ f' y := by
    intro x y hxy hEq
    dsimp [f'] at hEq
    split_ifs at hEq with hx1 hy1 hy1
    · exact @Coloring.valid _ (G.induce (cellCPrime G v 1 j)) _ c₁
        ⟨x.1, hx1⟩ ⟨y.1, hy1⟩ hxy hEq
    · exact Finset.disjoint_left.mp hdisj (hc₁ ⟨x.1, hx1⟩) (hEq ▸ hc₂ _)
    · exact Finset.disjoint_left.mp hdisj (hEq ▸ hc₁ ⟨y.1, hy1⟩) (hc₂ _)
    · exact @Coloring.valid _ (G.induce (cellCPrime G v 2 ℓ)) _ c₂
        ⟨x.1, (hsub x.2).resolve_left hx1⟩ ⟨y.1, (hsub y.2).resolve_left hy1⟩ hxy hEq
  let c' : (G.induce (allCellCPrime G v)).Coloring (Fin G.cliqueNum) :=
    Coloring.mk f' (fun {x y} hxy ↦ hf'_valid hxy)
  obtain ⟨c, _, _⟩ := extend_coloring_compl_cellC_one_two hG hv id Function.injective_id c'
    (fun i p hip y hy q hEq ↦ by
      change f' y = q at hEq
      dsimp [f'] at hEq
      split_ifs at hEq with hy1
      · exact mem_cellDFinset_iff.mp (hC₁_valid (hEq ▸ hc₁ ⟨y.1, hy1⟩)) y.1 hy1
      · have hy2 : y.1 ∈ cellCPrime G v 2 ℓ := (hsub y.2).resolve_left hy1
        exact mem_cellDFinset_iff.mp (hC₂_valid (hEq ▸ hc₂ ⟨y.1, hy2⟩)) y.1 hy2)
  exact ⟨c⟩

/-- **Case 2.1 of Theorem 3.4** (`p2p3gem_13.tex:332-362`):
Under Case 2 ($C_{r,s} = \emptyset$ for all $r \ge 3$), if $|D_{1,j} \cap D_{2,\ell}| \neq 1$,
then $\langle V(G) \setminus C_{1,2} \rangle$ is $\omega(G)$-colorable and $G$ is
$2\omega(G)$-colorable. -/
theorem case_2_1_colorable_two_mul_cliqueNum [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    (hcase2 : ∀ ⦃r s : ℕ⦄, (r, s) ∈ indexSetL G → 3 ≤ r → cellC G v r s = ∅)
    {j ℓ : ℕ} (h1j : (1, j) ∈ indexSetLPrime G) (h2ℓ : (2, ℓ) ∈ indexSetLPrime G)
    (hj_max : ∀ p : ℕ, (1, p) ∈ indexSetLPrime G → p ≠ j → cellCPrime G v 1 p = ∅)
    (hℓ_max : ∀ q : ℕ, (2, q) ∈ indexSetLPrime G → q ≠ ℓ → cellCPrime G v 2 q = ∅)
    (hcard_ne_one : Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) ≠ 1) :
    G.Colorable (2 * G.cliqueNum) := by
  classical
  cases nonempty_fintype V
  have hsub := allCellCPrime_subset_union_two hcase2 hj_max hℓ_max
  have h1j' := mem_indexSetLPrime_iff.mp h1j
  have h2ℓ' := mem_indexSetLPrime_iff.mp h2ℓ
  have h1j_L : (1, j) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨h1j'.1, h1j'.2.1, h1j'.2.2.1⟩
  have h2ℓ_L : (2, ℓ) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨h2ℓ'.1, h2ℓ'.2.1, h2ℓ'.2.2.1⟩
  let D₁ := cellDFinset G v 1 j
  let D₂ := cellDFinset G v 2 ℓ
  have hω₁_le : (G.induce (cellCPrime G v 1 j)).cliqueNum ≤ D₁.card :=
    (lemma_3_3_ii_cliqueNum_cellCPrime_le hG hv h1j_L h1j'.2.2.2).trans
      (natCard_cellD_le_card_cellDFinset 1 j)
  have hω₂_le : (G.induce (cellCPrime G v 2 ℓ)).cliqueNum ≤ D₂.card :=
    (lemma_3_3_ii_cliqueNum_cellCPrime_le hG hv h2ℓ_L h2ℓ'.2.2.2).trans
      (natCard_cellD_le_card_cellDFinset 2 ℓ)
  have hex_C : ∃ C₁ C₂ : Finset (Fin G.cliqueNum),
      C₁ ⊆ D₁ ∧ C₂ ⊆ D₂ ∧
      (G.induce (cellCPrime G v 1 j)).cliqueNum ≤ C₁.card ∧
      (G.induce (cellCPrime G v 2 ℓ)).cliqueNum ≤ C₂.card ∧
      Disjoint C₁ C₂ := by
    by_cases hD_empty : Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) = 0
    · refine ⟨D₁, D₂, Finset.Subset.rfl, Finset.Subset.rfl, hω₁_le, hω₂_le, ?_⟩
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [mem_cellDFinset_iff] at hq1 hq2
      have hvq : v (q.1 + 1) ∈ cellD G v 1 j ∩ cellD G v 2 ℓ :=
        ⟨mem_cellD_iff.mpr ⟨v_mem_cliqueSet v (by omega) (by omega), hq1⟩,
          mem_cellD_iff.mpr ⟨v_mem_cliqueSet v (by omega) (by omega), hq2⟩⟩
      have hpos : 0 < Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) :=
        @Nat.card_pos _ ⟨⟨v (q.1 + 1), hvq⟩⟩ _
      omega
    · have hcard2 : 2 ≤ Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) := by omega
      have hcard2_fin : 1 < Fintype.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) := by
        rw [← Nat.card_eq_fintype_card]; omega
      have hD_ne : (cellD G v 1 j ∩ cellD G v 2 ℓ).Nonempty := by
        obtain ⟨⟨x, hx⟩, _⟩ := Fintype.one_lt_card_iff.mp hcard2_fin
        exact ⟨x, hx⟩
      have hdisj_N := case_2_disjoint_cliqueNeighbors_of_inter_cellD_nonempty hG hv h1j h2ℓ hD_ne
      have hunion_eq : D₁ ∪ D₂ = Finset.univ := by
        ext q
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, D₁, D₂, mem_cellDFinset_iff]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨⟨s₁, hs₁, hadj₁⟩, ⟨s₂, hs₂, hadj₂⟩⟩
        have hvA : v (q.1 + 1) ∈ cliqueSet G v := v_mem_cliqueSet v (by omega) (by omega)
        exact Set.disjoint_left.mp hdisj_N
          (mem_cliqueNeighbors_iff.mpr ⟨hvA, s₁, hs₁, hadj₁⟩)
          (mem_cliqueNeighbors_iff.mpr ⟨hvA, s₂, hs₂, hadj₂⟩)
      have hcomp := case_2_1_isCompleteBetween_cellCPrime hG hv h1j h2ℓ hcard2
      have hsum_le : (G.induce (cellCPrime G v 1 j)).cliqueNum +
          (G.induce (cellCPrime G v 2 ℓ)).cliqueNum ≤ (D₁ ∪ D₂).card := by
        rw [hunion_eq, Finset.card_univ, Fintype.card_fin]
        exact case_2_1_cliqueNum_add_cliqueNum_le hcomp
      obtain ⟨C₁, C₂, hC₁, hC₂, hcard₁, hcard₂, hdisj⟩ :=
        exists_disjoint_subsets_of_add_le_card_union hω₁_le hω₂_le hsum_le
      exact ⟨C₁, C₂, hC₁, hC₂, le_of_eq hcard₁.symm, le_of_eq hcard₂.symm, hdisj⟩
  obtain ⟨C₁, C₂, hC₁_sub, hC₂_sub, hC₁_card, hC₂_card, hdisj⟩ := hex_C
  have hcol1 := colorable_compl_of_disjoint_finsets hG hv h1j h2ℓ hsub
    C₁ C₂ hdisj hC₁_card hC₂_card hC₁_sub hC₂_sub
  have h12L : (1, 2) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨by omega, by omega, by omega⟩
  have hP3 : IsP3UnionP2Free G := by
    rw [isP3UnionP2Free_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have hcol2 : (G.induce (cellC G v 1 2)).Colorable G.cliqueNum :=
    fact_2_1_i_colorable_cliqueNum hP3 hv h12L
  have htot := colorable_of_union_induce (fun x ↦ (em (x ∈ cellC G v 1 2)).symm) hcol1 hcol2
  exact htot.mono (by omega)

/-! ### 5. Case 2.2: $|D_{1,j} \cap D_{2,\ell}| = 1$ (`p2p3gem_13.tex:363-388`) -/

/-- **Case 2.2 unique non-neighbor in an $\omega(G)$-clique of $C_{1,2}$**
(`p2p3gem_13.tex:377-379`):
If $a \in C_{1,j}$ for $(1, j) \in L'$ and $S \subseteq C_{1,2}$ is an $\omega(G)$-clique of $G$,
then $a$ is non-adjacent to a unique vertex $x \in S$. -/
theorem case_2_2_existsUnique_not_adj_of_mem_cellC_one [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v)
    {j : ℕ} (h1j : (1, j) ∈ indexSetLPrime G)
    {a : V} (ha : a ∈ cellC G v 1 j)
    {S : Finset V} (hS_sub : (S : Set V) ⊆ cellC G v 1 2)
    (hS_cl : G.IsNClique G.cliqueNum S) :
    ∃! x : V, x ∈ S ∧ ¬ G.Adj a x := by
  classical
  have hP3 : IsEmpty (p3UnionP2Graph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have h1j' := mem_indexSetLPrime_iff.mp h1j
  have hex : ∃ x ∈ S, ¬ G.Adj a x := by
    by_contra hall
    push Not at hall
    have ha_not_in : a ∉ S := by
      intro haS
      exact Set.disjoint_left.mp
        (disjoint_cellC v (by intro h; have := congrArg Prod.snd h; dsimp at this; omega))
        ha (hS_sub haS)
    have hcl : G.IsClique ((insert a S : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact absurd rfl hxy
      · exact hall y hyS
      · exact (hall x hxS).symm
      · exact hS_cl.1 hxS hyS hxy
    have hle := hcl.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem ha_not_in, hS_cl.2] at hle
    omega
  obtain ⟨x, hxS, hnax⟩ := hex
  refine ⟨x, ⟨hxS, hnax⟩, fun y ⟨hyS, hnay⟩ ↦ ?_⟩
  by_contra hyx
  have hxy : G.Adj x y := hS_cl.1 hxS hyS (Ne.symm hyx)
  have hxC : x ∈ cellC G v 1 2 := hS_sub hxS
  have hyC : y ∈ cellC G v 1 2 := hS_sub hyS
  have ha2 : G.Adj a (v 2) :=
    adj_v_of_mem_cellC ha (by omega) (by omega) (by omega) (by omega)
  have hv2_v1 : G.Adj (v 2) (v 1) := hv.adj (by omega) (by omega) (by omega) (by omega) (by omega)
  have ha_ne_v1 : a ≠ v 1 := fun h ↦
    notMem_cliqueSet_of_mem_cellC ha (h ▸ v_mem_cliqueSet v (by omega) (by omega))
  have emb : p3UnionP2Graph ↪g G :=
    p3UnionP2GraphEmbedding ha2 hv2_v1 ha_ne_v1 (not_adj_vi_of_mem_cellC ha) hxy
      hnax hnay
      (fun h ↦ not_adj_vj_of_mem_cellC hxC h.symm)
      (fun h ↦ not_adj_vj_of_mem_cellC hyC h.symm)
      (fun h ↦ not_adj_vi_of_mem_cellC hxC h.symm)
      (fun h ↦ not_adj_vi_of_mem_cellC hyC h.symm)
  exact hP3.false emb

/-- **Case 2.2 coincidence of non-neighbors in $S \subseteq C_{1,2}$**
(`p2p3gem_13.tex:380-385`):
If $\omega(G) \ge 3$, $S \subseteq C_{1,2}$ is an $\omega(G)$-clique of $G$, and
$u_a, u_b \in C_{1,j}$ ($(1, j) \in L'$) satisfy $u_a u_b \notin E(G)$, then their non-neighbors
$x, y \in S$ satisfy $x = y$. -/
theorem case_2_2_eq_not_adj_of_not_adj [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) (hω3 : 3 ≤ G.cliqueNum)
    {j : ℕ} (h1j : (1, j) ∈ indexSetLPrime G)
    {ua ub : V} (hua : ua ∈ cellC G v 1 j) (hub : ub ∈ cellC G v 1 j)
    (hnab : ¬ G.Adj ua ub)
    {S : Finset V} (hS_sub : (S : Set V) ⊆ cellC G v 1 2)
    (hS_cl : G.IsNClique G.cliqueNum S)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S)
    (hnax : ¬ G.Adj ua x) (hnby : ¬ G.Adj ub y) :
    x = y := by
  classical
  by_contra hxy
  have hGem_emp : IsEmpty (gemGraph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  obtain ⟨_, _, ha_uniq⟩ :=
    case_2_2_existsUnique_not_adj_of_mem_cellC_one hG hv h1j hua hS_sub hS_cl
  obtain ⟨_, _, hb_uniq⟩ :=
    case_2_2_existsUnique_not_adj_of_mem_cellC_one hG hv h1j hub hS_sub hS_cl
  have ha_adj_of_ne : ∀ z ∈ S, z ≠ x → G.Adj ua z := by
    intro z hzS hzx
    by_contra hnaz
    exact hzx ((ha_uniq z ⟨hzS, hnaz⟩).trans (ha_uniq x ⟨hxS, hnax⟩).symm)
  have hb_adj_of_ne : ∀ z ∈ S, z ≠ y → G.Adj ub z := by
    intro z hzS hzy
    by_contra hnbz
    exact hzy ((hb_uniq z ⟨hzS, hnbz⟩).trans (hb_uniq y ⟨hyS, hnby⟩).symm)
  have hS_sdiff_ne : ((S.erase x).erase y).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hyS⟩),
      Finset.card_erase_of_mem hxS, hS_cl.2]
    omega
  obtain ⟨w, hw⟩ := hS_sdiff_ne
  have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
  have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
  have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding
      (ha_adj_of_ne w hwS hwx).symm
      (hS_cl.1 hwS hyS hwy)
      (hS_cl.1 hwS hxS hwx)
      (hb_adj_of_ne w hwS hwy).symm
      (ha_adj_of_ne y hyS (Ne.symm hxy))
      (hS_cl.1 hyS hxS (Ne.symm hxy))
      (hb_adj_of_ne x hxS hxy).symm
      hnax hnab (fun h ↦ hnby h.symm)
  exact hGem_emp.false emb

private theorem adj_of_reachable_of_isClusterGraph {W : Type*} {H : SimpleGraph W}
    (hH : H.IsClusterGraph) {u v : W} (hreach : H.Reachable u v) (huv : u ≠ v) :
    H.Adj u v := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact absurd rfl huv
  | @cons a b c hab _ ih =>
    by_cases hbc : b = c
    · subst hbc; exact hab
    · rw [isClusterGraph_iff] at hH
      exact hH hab (ih hbc) huv

private theorem isClique_connectedComponent_of_isClusterGraph {W : Type*} {H : SimpleGraph W}
    (hH : H.IsClusterGraph) (K : H.ConnectedComponent) :
    H.IsClique K.supp := by
  intro u hu v hv huv
  exact adj_of_reachable_of_isClusterGraph hH
    (ConnectedComponent.exact (hu.trans hv.symm)) huv

/-- **Case 2.2 of Theorem 3.4** (`p2p3gem_13.tex:363-388`):
Under Case 2 ($C_{r,s} = \emptyset$ for all $r \ge 3$), if $|D_{1,j} \cap D_{2,\ell}| = 1$,
then $G$ is $2\omega(G)$-colorable. -/
theorem case_2_2_colorable_two_mul_cliqueNum [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) (hω3 : 3 ≤ G.cliqueNum)
    (hcase2 : ∀ ⦃r s : ℕ⦄, (r, s) ∈ indexSetL G → 3 ≤ r → cellC G v r s = ∅)
    {j ℓ : ℕ} (h1j : (1, j) ∈ indexSetLPrime G) (h2ℓ : (2, ℓ) ∈ indexSetLPrime G)
    (hj_max : ∀ p : ℕ, (1, p) ∈ indexSetLPrime G → p ≠ j → cellCPrime G v 1 p = ∅)
    (hℓ_max : ∀ q : ℕ, (2, q) ∈ indexSetLPrime G → q ≠ ℓ → cellCPrime G v 2 q = ∅)
    (hcard_one : Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) = 1) :
    G.Colorable (2 * G.cliqueNum) := by
  classical
  cases nonempty_fintype V
  have hsub := allCellCPrime_subset_union_two hcase2 hj_max hℓ_max
  have h1j' := mem_indexSetLPrime_iff.mp h1j
  have h2ℓ' := mem_indexSetLPrime_iff.mp h2ℓ
  have h1j_L : (1, j) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨h1j'.1, h1j'.2.1, h1j'.2.2.1⟩
  have h2ℓ_L : (2, ℓ) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨h2ℓ'.1, h2ℓ'.2.1, h2ℓ'.2.2.1⟩
  let D₁ := cellDFinset G v 1 j
  let D₂ := cellDFinset G v 2 ℓ
  have hinter_le_one : (D₁ ∩ D₂).card ≤ 1 := by
    have hsub_inter : (D₁ ∩ D₂).image (fun q : Fin G.cliqueNum ↦ v (q.1 + 1)) ⊆
        (cellD G v 1 j ∩ cellD G v 2 ℓ).toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨q, hq, rfl⟩
      rw [Finset.mem_inter, mem_cellDFinset_iff, mem_cellDFinset_iff] at hq
      rw [Set.mem_toFinset, Set.mem_inter_iff, mem_cellD_iff, mem_cellD_iff]
      have hvA : v (q.1 + 1) ∈ cliqueSet G v := v_mem_cliqueSet v (by omega) (by omega)
      exact ⟨⟨hvA, hq.1⟩, ⟨hvA, hq.2⟩⟩
    have hinj :
        Set.InjOn (fun q : Fin G.cliqueNum ↦ v (q.1 + 1)) ↑(D₁ ∩ D₂) := by
      intro q₁ _ q₂ _ hEq
      have h1 : q₁.1 + 1 = q₂.1 + 1 :=
        hv.injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hEq
      exact Fin.ext (by omega)
    have hcard_img : ((D₁ ∩ D₂).image (fun q : Fin G.cliqueNum ↦ v (q.1 + 1))).card =
        (D₁ ∩ D₂).card := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card hsub_inter
    rw [hcard_img, Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard_one] at hle
    exact hle
  let C₁ : Finset (Option (Fin G.cliqueNum)) := insert none ((D₁ \ D₂).image Option.some)
  let C₂ : Finset (Option (Fin G.cliqueNum)) := D₂.image Option.some
  have hdisj_C : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨q, hq2, rfl⟩
    simp only [C₁, Finset.mem_insert, Finset.mem_image, reduceCtorEq, Option.some.injEq,
      false_or] at hx1
    rcases hx1 with ⟨q', hq1, rfl⟩
    exact (Finset.mem_sdiff.mp hq1).2 hq2
  have hC₁_card : (G.induce (cellCPrime G v 1 j)).cliqueNum ≤ C₁.card := by
    have hnone : none ∉ (D₁ \ D₂).image Option.some := by simp
    have hcard_C₁ : C₁.card = (D₁ \ D₂).card + 1 := by
      rw [Finset.card_insert_of_notMem hnone,
        Finset.card_image_of_injective _ (Option.some_injective _)]
    have hsplit : (D₁ \ D₂).card + (D₁ ∩ D₂).card = D₁.card :=
      Finset.card_sdiff_add_card_inter D₁ D₂
    have hω₁_le : (G.induce (cellCPrime G v 1 j)).cliqueNum ≤ D₁.card :=
      (lemma_3_3_ii_cliqueNum_cellCPrime_le hG hv h1j_L h1j'.2.2.2).trans
        (natCard_cellD_le_card_cellDFinset 1 j)
    omega
  have hC₂_card : (G.induce (cellCPrime G v 2 ℓ)).cliqueNum ≤ C₂.card := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _)]
    exact (lemma_3_3_ii_cliqueNum_cellCPrime_le hG hv h2ℓ_L h2ℓ'.2.2.2).trans
      (natCard_cellD_le_card_cellDFinset 2 ℓ)
  obtain ⟨c₁, hc₁⟩ := exists_coloring_cellCPrime_into_finset hG hv h1j C₁ hC₁_card
  obtain ⟨c₂, hc₂⟩ := exists_coloring_cellCPrime_into_finset hG hv h2ℓ C₂ hC₂_card
  let f' : allCellCPrime G v → Option (Fin G.cliqueNum) := fun x ↦
    if hx1 : x.1 ∈ cellCPrime G v 1 j then
      c₁ ⟨x.1, hx1⟩
    else
      c₂ ⟨x.1, (hsub x.2).resolve_left hx1⟩
  have hf'_valid : ∀ {x y : allCellCPrime G v}, G.Adj x.1 y.1 → f' x ≠ f' y := by
    intro x y hxy hEq
    dsimp [f'] at hEq
    split_ifs at hEq with hx1 hy1 hy1
    · exact @Coloring.valid _ (G.induce (cellCPrime G v 1 j)) _ c₁
        ⟨x.1, hx1⟩ ⟨y.1, hy1⟩ hxy hEq
    · exact Finset.disjoint_left.mp hdisj_C (hc₁ ⟨x.1, hx1⟩) (hEq ▸ hc₂ _)
    · exact Finset.disjoint_left.mp hdisj_C (hEq ▸ hc₁ ⟨y.1, hy1⟩) (hc₂ _)
    · exact @Coloring.valid _ (G.induce (cellCPrime G v 2 ℓ)) _ c₂
        ⟨x.1, (hsub x.2).resolve_left hx1⟩ ⟨y.1, (hsub y.2).resolve_left hy1⟩ hxy hEq
  let c' : (G.induce (allCellCPrime G v)).Coloring (Option (Fin G.cliqueNum)) :=
    Coloring.mk f' (fun {x y} hxy ↦ hf'_valid hxy)
  obtain ⟨c_compl, hc_on, hc_off⟩ := extend_coloring_compl_cellC_one_two hG hv
    Option.some (Option.some_injective _) c'
    (fun i p hip y hy q hEq ↦ by
      change f' y = some q at hEq
      dsimp [f'] at hEq
      split_ifs at hEq with hy1
      · have hmem := hc₁ ⟨y.1, hy1⟩
        rw [hEq] at hmem
        simp only [C₁, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
          reduceCtorEq, false_or, exists_eq_right] at hmem
        exact mem_cellDFinset_iff.mp (Finset.mem_sdiff.mp hmem).1 y.1 hy1
      · have hy2 : y.1 ∈ cellCPrime G v 2 ℓ := (hsub y.2).resolve_left hy1
        have hmem := hc₂ ⟨y.1, hy2⟩
        rw [hEq] at hmem
        simp only [C₂, Finset.mem_image, Option.some.injEq, exists_eq_right] at hmem
        exact mem_cellDFinset_iff.mp hmem y.1 hy2)
  have hnone_in_C1j : ∀ x : ↥((cellC G v 1 2)ᶜ), c_compl x = none →
      x.1 ∈ cellCPrime G v 1 j := by
    intro x hnone
    by_cases hx' : x.1 ∈ allCellCPrime G v
    · rw [hc_on x hx'] at hnone
      change f' ⟨x.1, hx'⟩ = none at hnone
      dsimp [f'] at hnone
      split_ifs at hnone with hx1
      · exact hx1
      · have hmem := hc₂ ⟨x.1, (hsub hx').resolve_left hx1⟩
        rw [hnone] at hmem
        simp [C₂] at hmem
    · obtain ⟨q, hq⟩ := hc_off x hx'
      rw [← hq] at hnone
      cases hnone
  let U : Set V := {u : V | ∃ h : u ∉ cellC G v 1 2, c_compl ⟨u, h⟩ = none}
  have hU_sub : U ⊆ cellC G v 1 j := fun u ⟨hu, hnone⟩ ↦
    cellCPrime_subset_cellC G v 1 j (hnone_in_C1j ⟨u, hu⟩ hnone)
  have hU_indep : ∀ ua ∈ U, ∀ ub ∈ U, ¬ G.Adj ua ub := by
    rintro ua ⟨hua, ha_none⟩ ub ⟨hub, hb_none⟩ hadj
    exact @Coloring.valid _ (G.induce (cellC G v 1 2)ᶜ) _ c_compl
      ⟨ua, hua⟩ ⟨ub, hub⟩ hadj (ha_none.trans hb_none.symm)
  have h12L : (1, 2) ∈ indexSetL G := mem_indexSetL_iff.mpr ⟨by omega, by omega, by omega⟩
  have hP3 : IsP3UnionP2Free G := by
    rw [isP3UnionP2Free_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  have hcl_12 : (G.induce (cellC G v 1 2)).IsClusterGraph :=
    fact_2_1_i_isClusterGraph hP3 hv h12L
  have hcomp_col : ∀ K : (G.induce (cellC G v 1 2)).ConnectedComponent,
      ∃ g : cellC G v 1 2 → Option (Fin (G.cliqueNum - 1)),
        Set.InjOn g K.supp ∧ ∀ y ∈ K.supp, g y = none → ∀ u ∈ U, ¬ G.Adj u y.1 := by
    intro K
    have hK_cl : (G.induce (cellC G v 1 2)).IsClique K.supp :=
      isClique_connectedComponent_of_isClusterGraph hcl_12 K
    let S_sub : Finset (cellC G v 1 2) := K.supp.toFinset
    let S : Finset V := S_sub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_sub : (S : Set V) ⊆ cellC G v 1 2 := by
      intro x hx
      simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hx
      rcases hx with ⟨a, _, rfl⟩
      exact a.2
    have hS_cl : G.IsClique (S : Set V) := by
      intro x hx y hy hxy
      simp only [S, S_sub, Finset.coe_map, Function.Embedding.coeFn_mk, Set.coe_toFinset,
        Set.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hK_cl ha hb (fun h ↦ hxy (congrArg Subtype.val h))
    have hS_le : S.card ≤ G.cliqueNum := hS_cl.card_le_cliqueNum
    have hcard_eq : Fintype.card ↥K.supp = S.card := by
      rw [Finset.card_map, Set.toFinset_card]
    by_cases hlt : Fintype.card ↥K.supp ≤ G.cliqueNum - 1
    · let e₀ : ↥K.supp ↪ Fin (G.cliqueNum - 1) :=
        (Fintype.equivFin ↥K.supp).toEmbedding.trans (Fin.castLEEmb hlt)
      let g : cellC G v 1 2 → Option (Fin (G.cliqueNum - 1)) := fun y ↦
        if hy : y ∈ K.supp then some (e₀ ⟨y, hy⟩) else none
      refine ⟨g, ?_, fun y hyK hy_none ↦ ?_⟩
      · intro y₁ hy₁ y₂ hy₂ hEq
        dsimp [g] at hEq; split_ifs at hEq
        exact congrArg Subtype.val (e₀.injective (Option.some.inj hEq))
      · dsimp [g] at hy_none; split_ifs at hy_none
    · have hS_card : S.card = G.cliqueNum := by omega
      have hK_card : Fintype.card ↥K.supp = G.cliqueNum := by omega
      have hS_Ncl : G.IsNClique G.cliqueNum S := ⟨hS_cl, hS_card⟩
      have hex_z : ∃ z : ↥K.supp, ∀ u ∈ U, ¬ G.Adj u z.1.1 := by
        by_cases hU_ne : U.Nonempty
        · obtain ⟨u₀, hu₀⟩ := hU_ne
          obtain ⟨z₀, ⟨hz₀S, hnu₀z₀⟩, _⟩ :=
            case_2_2_existsUnique_not_adj_of_mem_cellC_one hG hv h1j (hU_sub hu₀) hS_sub hS_Ncl
          have hz₀_map := hz₀S
          rw [Finset.mem_map] at hz₀_map
          rcases hz₀_map with ⟨z₁, hz₁_sub, rfl⟩
          rw [Set.mem_toFinset] at hz₁_sub
          refine ⟨⟨z₁, hz₁_sub⟩, fun u hu h_adj ↦ ?_⟩
          obtain ⟨w, ⟨hwS, hnuw⟩, _⟩ :=
            case_2_2_existsUnique_not_adj_of_mem_cellC_one hG hv h1j (hU_sub hu) hS_sub hS_Ncl
          have hEq := case_2_2_eq_not_adj_of_not_adj hG hv hω3 h1j
            (hU_sub hu₀) (hU_sub hu) (hU_indep u₀ hu₀ u hu) hS_sub hS_Ncl
            hz₀S hwS hnu₀z₀ hnuw
          exact hnuw (hEq ▸ h_adj)
        · rw [Set.not_nonempty_iff_eq_empty] at hU_ne
          have hK_ne : Nonempty ↥K.supp := Fintype.card_pos_iff.mp (by omega)
          exact ⟨Classical.arbitrary ↥K.supp, fun u hu ↦ by rw [hU_ne] at hu; exact False.elim hu⟩
      obtain ⟨z, hz⟩ := hex_z
      have hcompl_card : Fintype.card {y : ↥K.supp // y ≠ z} = G.cliqueNum - 1 := by
        rw [Fintype.card_subtype_compl, hK_card, Fintype.card_unique]
      let e₁ : {y : ↥K.supp // y ≠ z} ≃ Fin (G.cliqueNum - 1) :=
        Fintype.equivFinOfCardEq hcompl_card
      let g : cellC G v 1 2 → Option (Fin (G.cliqueNum - 1)) := fun y ↦
        if hy : y ∈ K.supp then
          if h : (⟨y, hy⟩ : ↥K.supp) = z then none else some (e₁ ⟨⟨y, hy⟩, h⟩)
        else none
      refine ⟨g, ?_, fun y hyK hy_none ↦ ?_⟩
      · intro y₁ hy₁ y₂ hy₂ hEq
        dsimp [g] at hEq
        split_ifs at hEq with h1z h2z h2z
        · exact congrArg Subtype.val (h1z.trans h2z.symm)
        · exact congrArg (fun w : {y : ↥K.supp // y ≠ z} ↦ w.1.1)
            (e₁.injective (Option.some.inj hEq))
      · dsimp [g] at hy_none
        split_ifs at hy_none with hyz
        have hy_eq : y = z.1 := congrArg Subtype.val hyz
        rw [hy_eq]; exact hz
  let gK : (G.induce (cellC G v 1 2)).ConnectedComponent →
      cellC G v 1 2 → Option (Fin (G.cliqueNum - 1)) := fun K ↦ (hcomp_col K).choose
  have hgK_inj : ∀ K, Set.InjOn (gK K) K.supp := fun K ↦ (hcomp_col K).choose_spec.1
  have hgK_none : ∀ K, ∀ y ∈ K.supp, gK K y = none → ∀ u ∈ U, ¬ G.Adj u y.1 :=
    fun K ↦ (hcomp_col K).choose_spec.2
  let map12 : Option (Fin (G.cliqueNum - 1)) →
      Option (Fin G.cliqueNum) ⊕ Fin (G.cliqueNum - 1)
    | none => Sum.inl none
    | some r => Sum.inr r
  have hmap12_inj : Function.Injective map12 := by
    rintro (_ | r₁) (_ | r₂) hEq
    · rfl
    · cases hEq
    · cases hEq
    · exact congrArg Option.some (Sum.inr.inj hEq)
  let f_all : V → Option (Fin G.cliqueNum) ⊕ Fin (G.cliqueNum - 1) := fun x ↦
    if hx : x ∈ cellC G v 1 2 then
      let a : cellC G v 1 2 := ⟨x, hx⟩
      map12 (gK ((G.induce (cellC G v 1 2)).connectedComponentMk a) a)
    else
      Sum.inl (c_compl ⟨x, hx⟩)
  have hf_all_valid : ∀ {x y : V}, G.Adj x y → f_all x ≠ f_all y := by
    intro x y hxy hEq
    dsimp [f_all] at hEq
    split_ifs at hEq with hx hy hy
    · let ax : cellC G v 1 2 := ⟨x, hx⟩
      let ay : cellC G v 1 2 := ⟨y, hy⟩
      have hadj_ind : (G.induce (cellC G v 1 2)).Adj ax ay := hxy
      have hK_eq : (G.induce (cellC G v 1 2)).connectedComponentMk ax =
          (G.induce (cellC G v 1 2)).connectedComponentMk ay :=
        ConnectedComponent.eq.mpr ⟨Walk.cons hadj_ind Walk.nil⟩
      change map12 (gK ((G.induce (cellC G v 1 2)).connectedComponentMk ax) ax) =
        map12 (gK ((G.induce (cellC G v 1 2)).connectedComponentMk ay) ay) at hEq
      rw [← hK_eq] at hEq
      have hax_eq_ay : ax = ay :=
        hgK_inj _ (rfl : ax ∈ _) (hK_eq.symm : ay ∈ _) (hmap12_inj hEq)
      exact hxy.ne (congrArg Subtype.val hax_eq_ay)
    · let ax : cellC G v 1 2 := ⟨x, hx⟩
      let K := (G.induce (cellC G v 1 2)).connectedComponentMk ax
      change map12 (gK K ax) = Sum.inl (c_compl ⟨y, hy⟩) at hEq
      rcases hg_val : gK K ax with _ | r
      · rw [hg_val] at hEq; dsimp [map12] at hEq
        exact hgK_none K ax rfl hg_val y ⟨hy, (Sum.inl.inj hEq).symm⟩ hxy.symm
      · rw [hg_val] at hEq; dsimp [map12] at hEq; cases hEq
    · let ay : cellC G v 1 2 := ⟨y, hy⟩
      let K := (G.induce (cellC G v 1 2)).connectedComponentMk ay
      change Sum.inl (c_compl ⟨x, hx⟩) = map12 (gK K ay) at hEq
      rcases hg_val : gK K ay with _ | r
      · rw [hg_val] at hEq; dsimp [map12] at hEq
        exact hgK_none K ay rfl hg_val x ⟨hx, Sum.inl.inj hEq⟩ hxy
      · rw [hg_val] at hEq; dsimp [map12] at hEq; cases hEq
    · exact @Coloring.valid _ (G.induce (cellC G v 1 2)ᶜ) _ c_compl
        ⟨x, hx⟩ ⟨y, hy⟩ hxy (Sum.inl.inj hEq)
  have hcard_colors :
      Fintype.card (Option (Fin G.cliqueNum) ⊕ Fin (G.cliqueNum - 1)) = 2 * G.cliqueNum := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]; omega
  let e_col : Option (Fin G.cliqueNum) ⊕ Fin (G.cliqueNum - 1) ≃ Fin (2 * G.cliqueNum) :=
    (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin hcard_colors))
  exact ⟨Coloring.mk (fun x ↦ e_col (f_all x))
    (fun {x y} hxy hEq ↦ hf_all_valid hxy (e_col.injective hEq))⟩

/-! ### 6. Theorem 3.4 (`\label{p2p3gem}`, `p2p3gem_13.tex:272-274`) -/

/-- **Theorem 3.4** (`\label{p2p3gem}`, `p2p3gem_13.tex:272-274`), colorability form:
Every finite $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$ is $2\omega(G)$-colorable. -/
theorem theorem_3_4_colorable_two_mul_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsP3UnionP2GemFree G) : G.Colorable (2 * G.cliqueNum) := by
  classical
  by_cases hω2 : G.cliqueNum ≤ 2
  · exact colorable_two_mul_cliqueNum_of_cliqueNum_le_two hG hω2
  · have hω3 : 3 ≤ G.cliqueNum := by omega
    have hne : Nonempty V := by
      obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
      have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.2]; omega)
      exact ⟨hKne.choose⟩
    obtain ⟨v, hv⟩ := exists_isMaxCliqueEnum G
    by_cases hcase1 : ∃ r s : ℕ, (r, s) ∈ indexSetL G ∧ 3 ≤ r ∧ (cellC G v r s).Nonempty
    · obtain ⟨r, s, hrs, hr3, hrs_ne⟩ := hcase1
      exact case_1_colorable_two_mul_cliqueNum hG hv hrs hr3 hrs_ne
    · have hcase2 : ∀ ⦃r s : ℕ⦄, (r, s) ∈ indexSetL G → 3 ≤ r → cellC G v r s = ∅ := by
        intro r s hrs hr3
        rw [← Set.not_nonempty_iff_eq_empty]
        exact fun hne ↦ hcase1 ⟨r, s, hrs, hr3, hne⟩
      obtain ⟨j, h1j, hj_max⟩ := exists_unique_row_index hG hv hω3 1 (by omega) (by omega)
      obtain ⟨ℓ, h2ℓ, hℓ_max⟩ := exists_unique_row_index hG hv hω3 2 (by omega) (by omega)
      by_cases hcard : Nat.card ↥(cellD G v 1 j ∩ cellD G v 2 ℓ) = 1
      · exact case_2_2_colorable_two_mul_cliqueNum hG hv hω3 hcase2 h1j h2ℓ hj_max hℓ_max hcard
      · exact case_2_1_colorable_two_mul_cliqueNum hG hv hcase2 h1j h2ℓ hj_max hℓ_max hcard

/-- **Theorem 3.4** (`\label{p2p3gem}`, `p2p3gem_13.tex:272-274`):
If $G$ is a finite $\{P_3 \cup P_2, \text{gem}\}$-free graph, then
$\chi(G) \le 2\omega(G)$. -/
theorem theorem_3_4_chromaticNumber_le_two_mul_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsP3UnionP2GemFree G) :
    G.chromaticNumber ≤ (2 * G.cliqueNum : ℕ) := by
  rw [chromaticNumber_le_iff_colorable]
  exact theorem_3_4_colorable_two_mul_cliqueNum hG

/-- The pair $\{P_3 \cup P_2, \text{gem}\}$ is $\chi$-bounded by the linear binding function
$f(\omega) = 2\omega$ (`p2p3gem_13.tex:271-274`). -/
theorem isChiBoundedClassWith_p3UnionP2Graph_gemGraph_two_mul :
    IsChiBoundedClassWith (FreePairGraphClass p3UnionP2Graph gemGraph) (fun ω ↦ 2 * ω) := by
  rw [isChiBoundedClassWith_def]
  intro W _ G hG
  rw [freePairGraphClass_apply] at hG
  exact theorem_3_4_chromaticNumber_le_two_mul_cliqueNum
    ((isP3UnionP2GemFree_iff G).mpr hG)

/-- The pair $\{P_3 \cup P_2, \text{gem}\}$ defines a $\chi$-bounded hereditary graph class
(`p2p3gem_13.tex:271-274`). -/
theorem isChiBoundedClass_p3UnionP2Graph_gemGraph :
    IsChiBoundedClass (FreePairGraphClass p3UnionP2Graph gemGraph) := by
  rw [isChiBoundedClass_def]
  exact ⟨fun ω ↦ 2 * ω, isChiBoundedClassWith_p3UnionP2Graph_gemGraph_two_mul⟩

end

end Papers.arxiv_2305_11757
