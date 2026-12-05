module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Nandi, "Matrices with simple symmetric
   digraphs and their group inverses", arXiv:2312.08691, https://arxiv.org/abs/2312.08691.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08691.GroupInverse

/-!
# Classification of Matrices Whose Group Inverse Also Lies in Class $\mathcal{D}$

This module formalizes Section 3 (along with Theorem 1.3 and Theorem 1.5) of Raju Nandi's
preprint (`arXiv:2312.08691`), classifying all matrices $A$ with strongly connected digraph
$D(A) \in \mathcal{D}$ and $\Delta_A \neq 0$ whose group inverse $A^{\#}$ also has digraph
$D(A^{\#}) \in \mathcal{D}$:

1. **Nonzero characterization and Corollary 3.4 (`ssd2`)**:
   - `IsClassD.drazinInverse_ne_zero_iff_isMaximallyMatchable`: $(A^{\#})_{ij} \neq 0$ iff `i, j`
     are maximally matchable in $D(A)$.
   - `IsClassD.isStronglyConnected_matrixDigraph_drazinInverse`: $D(A^{\#})$ is strongly
     connected.
   - `IsClassD.isSimpleSymmetric_matrixDigraph_drazinInverse`: $D(A^{\#})$ is a strongly connected
     simple symmetric digraph.
2. **Tree specialization (Theorem 1.3, `treeresult`)**:
   - `IsTreeDigraph.drazinInverse_eq_deltaMatrix_inv_smul` and `IsTreeDigraph.drazinInverse_apply`:
     specialization of Theorem 1.4 (`finalresult`) to tree digraphs $D(A) \in \mathcal{D}$
     (Nandi–Sivakumar 2022, Theorem 1.4).
3. **Preservation of star-tree and corona digraphs (Proposition 3.5)**:
   - `IsStarTreeDigraph.matrixDigraph_drazinInverse`: if $D(A)$ is a star tree digraph and
     $\Delta_A \neq 0$, then $D(A^{\#}) = D(A)$ is a star tree digraph.
   - `isCoronaDigraph_toDigraph_corona`: every Frucht–Harary $K_1$-corona `G.corona ⊤` yields a
     corona digraph.
   - `IsCoronaDigraph.existsUnique_maxMatchings_isPerfectMatching` and
     `IsCoronaDigraph.deltaMatrix_ne_zero`: every finite corona digraph has a unique maximum
     matching (which is perfect), so $\Delta_A \neq 0$ holds automatically over any domain.
   - `IsCoronaDigraph.isUnit_and_drazinInverse_eq_inv` and
     `IsCoronaDigraph.matrixDigraph_drazinInverse`: over any field, if $D(A)$ is a corona
     digraph (even without strong connectivity), `A` is invertible with `drazinInverse A = A⁻¹`
     and $D(A^{\#})$ is a corona digraph.
4. **Main classification theorem (Theorem 1.5)**:
   - `IsClassD.matrixDigraph_drazinInverse_isClassD_iff`: over any field $F$, for $A$ with
     strongly connected $D(A) \in \mathcal{D}$ and $\Delta_A \neq 0$, $D(A^{\#}) \in \mathcal{D}$ if
     and only if $D(A)$ is a corona digraph or a star tree digraph.

## Main declarations

* `Papers.arxiv_2312_08691.IsClassD.drazinInverse_ne_zero_iff_isMaximallyMatchable`
* `Papers.arxiv_2312_08691.IsClassD.isSimpleSymmetric_matrixDigraph_drazinInverse`
* `Papers.arxiv_2312_08691.IsTreeDigraph.drazinInverse_eq_deltaMatrix_inv_smul`
* `Papers.arxiv_2312_08691.IsStarTreeDigraph.matrixDigraph_drazinInverse`
* `Papers.arxiv_2312_08691.isCoronaDigraph_toDigraph_corona`
* `Papers.arxiv_2312_08691.IsCoronaDigraph.existsUnique_maxMatchings_isPerfectMatching`
* `Papers.arxiv_2312_08691.IsCoronaDigraph.deltaMatrix_ne_zero`
* `Papers.arxiv_2312_08691.IsCoronaDigraph.matrixDigraph_drazinInverse`
* `Papers.arxiv_2312_08691.IsClassD.matrixDigraph_drazinInverse_isClassD_iff`
-/

@[expose] public section

namespace Papers.arxiv_2312_08691

/-! ### 1. Exact Support of $D(A^{\#})$ and Corollary 3.4 -/

section SupportAndSimpleSymmetric

variable {V F : Type*}

/-- Over any field `F`, for `A` with strongly connected `D(A) ∈ \mathcal{D}` and
`deltaMatrix A ≠ 0`, `(drazinInverse A) i j ≠ 0 ↔ IsMaximallyMatchable (matrixDigraph A) i j`. -/
theorem IsClassD.drazinInverse_ne_zero_iff_isMaximallyMatchable [Fintype V] [DecidableEq V]
    [Field F] {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0) {i j : V} :
    drazinInverse A i j ≠ 0 ↔ IsMaximallyMatchable (matrixDigraph A) i j := by
  refine ⟨fun hne ↦ ?_, hD.drazinInverse_ne_zero_of_isMaximallyMatchable hconn hdelta⟩
  by_contra hnot
  rw [hD.drazinInverse_apply hconn hdelta, muEntry_of_not_isMaximallyMatchable hnot, zero_div]
    at hne
  exact hne rfl

/-- Adjacency in `matrixDigraph (drazinInverse A)` is equivalent to `IsMaximallyMatchable`. -/
theorem IsClassD.matrixDigraph_drazinInverse_adj_iff [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0) {i j : V} :
    (matrixDigraph (drazinInverse A)).Adj i j ↔ IsMaximallyMatchable (matrixDigraph A) i j :=
  hD.drazinInverse_ne_zero_iff_isMaximallyMatchable hconn hdelta

/-- In `D ∈ \mathcal{D}` with `3 ≤ Fintype.card V` and strong connectivity, every pendant cycle
`s(p, q)` gives a maximally matchable pair `(p, q)`. -/
theorem IsClassD.isMaximallyMatchable_of_pendant [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {p q : V} (hp : IsPendant D p) (hqp : D.Adj q p) : IsMaximallyMatchable D p q := by
  classical
  have hq_np : IsNonPendant D q := fun hq ↦
    hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hp hq (hD.isSymmetric hqp)
  have hqQ : q ∈ nonPendantFinset D := mem_nonPendantFinset_iff.mpr hq_np
  have hp_mem : p ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hp, hqp⟩
  obtain ⟨M0, hM0⟩ := maxMatchings_nonempty D
  obtain ⟨f0, ⟨hf0_mem, _⟩, _⟩ :=
    hD.existsUnique_choice_of_isMaximumMatching hconn hcard (mem_maxMatchings_iff.mp hM0)
  let g : ∀ r ∈ nonPendantFinset D, V := fun r hr ↦ if r = q then p else f0 r hr
  have hg_mem : ∀ r (hr : r ∈ nonPendantFinset D), g r hr ∈ pendantNeighbors D r := by
    intro r hr; dsimp only [g]
    split_ifs with hrq
    · subst hrq; exact hp_mem
    · exact hf0_mem r hr
  have hMg := mem_maxMatchings_iff.mpr
    (hD.isMaximumMatching_matchingOfChoice hconn hcard g hg_mem)
  have hpq_mem : s(p, q) ∈ matchingOfChoice D g := by
    rw [Sym2.eq_swap, mem_matchingOfChoice_iff]
    exact ⟨q, hqQ, by simp [g]⟩
  exact ⟨matchingOfChoice D g, mem_matchingChainMatchings_iff.mpr ⟨hMg, [p, q],
    isCycleChain_pair_iff.mpr (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hqp)),
    isAlternatingChain_pair_iff.mpr hpq_mem⟩⟩

/-- Over any field `F`, if `D(A) ∈ \mathcal{D}` is strongly connected and `deltaMatrix A ≠ 0`,
then `D(drazinInverse A)` is strongly connected. -/
theorem IsClassD.isStronglyConnected_matrixDigraph_drazinInverse [Fintype V] [DecidableEq V]
    [Field F] {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0) :
    (matrixDigraph (drazinInverse A)).IsStronglyConnected := by
  classical
  let D := matrixDigraph A
  let D' := matrixDigraph (drazinInverse A)
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  by_cases hle2 : Fintype.card V ≤ 2
  · by_cases hc0 : Fintype.card V = 0
    · intro u; exact (Fintype.card_eq_zero_iff.mp hc0).elim u
    · have hc2 : Fintype.card V = 2 := by omega
      intro u v
      by_cases huv : u = v
      · subst huv; exact .refl
      · obtain ⟨hmm, _, _⟩ := hD.isSimpleSymmetric.muEntry_card_eq_two hconn hc2 huv
        exact Relation.ReflTransGen.single
          ((hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr hmm)
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hadj_pq : ∀ {p q : V}, IsPendant D p → D.Adj q p → D'.Adj p q ∧ D'.Adj q p := by
      intro p q hp hqp
      have hmm := hD.isMaximallyMatchable_of_pendant hconn h3 hp hqp
      exact ⟨(hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr hmm,
        (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr
          ((isMaximallyMatchable_comm D q p).mp hmm)⟩
    have hstep : ∀ {a b : V}, D.Adj a b → Relation.ReflTransGen D'.Adj a b := by
      intro a b hab
      by_cases ha : IsPendant D a
      · exact Relation.ReflTransGen.single (hadj_pq ha (hD.isSymmetric hab)).1
      · by_cases hb : IsPendant D b
        · exact Relation.ReflTransGen.single (hadj_pq hb hab).2
        · have hab_ne : a ≠ b := hD.isSimpleSymmetric.ne_of_adj hab
          obtain ⟨p₁, hp₁, hap₁⟩ := hD.exists_pendant_adj ha
          obtain ⟨p₂, hp₂, hbp₂⟩ := hD.exists_pendant_adj hb
          obtain ⟨hL, M, hM, halt⟩ :=
            hD.isMaximallyMatchable_pendant_four hconn h3 hp₁ hap₁ hp₂ hbp₂ hab_ne hab
          have hp₁₂ : IsMaximallyMatchable D p₁ p₂ :=
            ⟨M, mem_matchingChainMatchings_iff.mpr ⟨hM, [p₁, a, b, p₂], hL, halt⟩⟩
          have ha_p1 : D'.Adj a p₁ := (hadj_pq hp₁ hap₁).2
          have hp1_p2 : D'.Adj p₁ p₂ :=
            (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr hp₁₂
          have hp2_b : D'.Adj p₂ b := (hadj_pq hp₂ hbp₂).1
          exact Relation.ReflTransGen.head ha_p1
            (Relation.ReflTransGen.head hp1_p2 (Relation.ReflTransGen.single hp2_b))
    intro u v
    have huv := hconn u v
    induction huv with
    | refl => exact .refl
    | @tail b c _ hbc ih => exact ih.trans (hstep hbc)

/-- Over any field `F`, if `D(A) ∈ \mathcal{D}` is strongly connected and `deltaMatrix A ≠ 0`,
then `D(drazinInverse A)` is a strongly connected simple symmetric digraph. -/
theorem IsClassD.isSimpleSymmetric_matrixDigraph_drazinInverse [Fintype V] [DecidableEq V]
    [Field F] {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0) :
    IsSimpleSymmetric (matrixDigraph (drazinInverse A)) ∧
      (matrixDigraph (drazinInverse A)).IsStronglyConnected := by
  refine ⟨⟨fun i hi ↦ ?_, fun i j hij ↦ ?_⟩,
    hD.isStronglyConnected_matrixDigraph_drazinInverse hconn hdelta⟩
  · have hmm := (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mp hi
    exact hmm.ne rfl
  · rw [hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta] at hij ⊢
    exact (isMaximallyMatchable_comm (matrixDigraph A) j i).mp hij

end SupportAndSimpleSymmetric

/-! ### 2. Tree Digraph Specialization (Theorem 1.3) -/

section TreeResult

variable {V F : Type*}

/-- Over any field `F`, for a matrix `A` with tree digraph `D(A) ∈ \mathcal{D}` and
`deltaMatrix A ≠ 0`, `A` is group invertible and
`drazinInverse A = (deltaMatrix A)⁻¹ • graphicalNumeratorMatrix A`. -/
theorem IsTreeDigraph.drazinInverse_eq_deltaMatrix_inv_smul [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (htree : IsTreeDigraph (matrixDigraph A)) (hD : IsClassD (matrixDigraph A))
    (hdelta : deltaMatrix A ≠ 0) :
    IsGroupInvertible A ∧
      drazinInverse A = (deltaMatrix A)⁻¹ • graphicalNumeratorMatrix A :=
  hD.drazinInverse_eq_deltaMatrix_inv_smul htree.1 hdelta

/-- Entrywise formula for a tree digraph `D(A) ∈ \mathcal{D}` with `deltaMatrix A ≠ 0`:
`(drazinInverse A) i j = muEntry A i j / deltaMatrix A`. -/
theorem IsTreeDigraph.drazinInverse_apply [Fintype V] [DecidableEq V] [Field F] {A : Matrix V V F}
    (htree : IsTreeDigraph (matrixDigraph A)) (hD : IsClassD (matrixDigraph A))
    (hdelta : deltaMatrix A ≠ 0) (i j : V) :
    drazinInverse A i j = muEntry A i j / deltaMatrix A :=
  hD.drazinInverse_apply htree.1 hdelta i j

end TreeResult

/-! ### 3. Star-Tree and Corona Preservation (Proposition 3.5) -/

section StarAndCorona

variable {V F : Type*}

private lemma pendant_of_starGraph_ne {r i : V} (hir : i ≠ r) :
    IsPendant (SimpleGraph.starGraph r).toDigraph i := by
  rw [(isSimpleSymmetric_toDigraph (SimpleGraph.starGraph r)).isPendant_iff_existsUnique_adj]
  refine ⟨r, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
    exact ⟨hir, .inr rfl⟩
  · dsimp only at hk
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj] at hk
    rcases hk.2 with rfl | rfl
    · exact (hir rfl).elim
    · rfl

/-- Over any field `F`, if `D(A)` is a star tree digraph and `deltaMatrix A ≠ 0`, then
`D(drazinInverse A) = D(A)` and in particular `D(drazinInverse A)` is a star tree digraph. -/
theorem IsStarTreeDigraph.matrixDigraph_drazinInverse [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hstar : IsStarTreeDigraph (matrixDigraph A)) (hdelta : deltaMatrix A ≠ 0) :
    matrixDigraph (drazinInverse A) = matrixDigraph A ∧
      IsStarTreeDigraph (matrixDigraph (drazinInverse A)) := by
  classical
  obtain ⟨r, hr⟩ := hstar
  have htree : IsTreeDigraph (matrixDigraph A) := hr ▸
    isTreeDigraph_toDigraph_of_isTree (SimpleGraph.isTree_starGraph r)
  have hconn : (matrixDigraph A).IsStronglyConnected := htree.1
  have hsymm : IsSimpleSymmetric (matrixDigraph A) := htree.isSimpleSymmetric
  by_cases hc1 : Fintype.card V ≤ 1
  · have heq_A0 : A = 0 := by
      ext i j
      have hij : i = j := Fintype.card_le_one_iff_subsingleton.mp hc1 |>.elim i j
      subst hij
      by_contra hne
      exact hsymm.isLoopless i hne
    have hdi0 : drazinInverse A = 0 := by
      rw [heq_A0]
      exact drazinInverse_zero
    have heq : matrixDigraph (drazinInverse A) = matrixDigraph A := by
      rw [hdi0, heq_A0]
    exact ⟨heq, heq.symm ▸ ⟨r, hr⟩⟩
  · have h2 : 2 ≤ Fintype.card V := by omega
    have hD : IsClassD (matrixDigraph A) := by
      rw [isClassD_iff]
      refine ⟨hsymm, fun i hi ↦ ?_⟩
      by_cases hir : i = r
      · subst hir
        obtain ⟨p, hpi⟩ := Fintype.exists_ne_of_one_lt_card h2 i
        refine ⟨p, ?_, ?_⟩
        · rw [hr]; exact pendant_of_starGraph_ne hpi
        · rw [hr, SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
          exact ⟨hpi.symm, .inl rfl⟩
      · exfalso
        exact hi (hr ▸ pendant_of_starGraph_ne hir)
    have heq : matrixDigraph (drazinInverse A) = matrixDigraph A := by
      ext i j
      rw [hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta]
      by_cases hle2 : Fintype.card V ≤ 2
      · have hc2 : Fintype.card V = 2 := by omega
        constructor
        · intro hmm
          exact (hsymm.card_eq_two_structure hconn hc2 i j hmm.ne).1
        · intro hij
          exact (hsymm.muEntry_card_eq_two hconn hc2 (hsymm.ne_of_adj hij)).1
      · have h3 : 3 ≤ Fintype.card V := by omega
        have hpend_all : ∀ x : V, x ≠ r → IsPendant (matrixDigraph A) x := fun x hxr ↦ by
          rw [hr]; exact pendant_of_starGraph_ne hxr
        have hr_np : IsNonPendant (matrixDigraph A) r := by
          intro hrp
          have hex : ∃ a b : V, a ≠ r ∧ b ≠ r ∧ a ≠ b := by
            by_contra hnone
            push Not at hnone
            have hcard2 : Fintype.card V ≤ 2 := by
              by_cases hne : ∃ a : V, a ≠ r
              · obtain ⟨a, har⟩ := hne
                have hsub : (Finset.univ : Finset V) ⊆ {r, a} := fun x _ ↦ by
                  by_cases hxr : x = r
                  · simp [hxr]
                  · simp [hnone a x har hxr]
                calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
                  _ ≤ ({r, a} : Finset V).card := Finset.card_le_card hsub
                  _ ≤ 2 := Finset.card_le_two
              · push Not at hne
                have hle1 : Fintype.card V ≤ 1 :=
                  Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hne a).trans (hne b).symm⟩
                omega
            omega
          obtain ⟨a, b, har, hbr, hab⟩ := hex
          have hadj_ra : (matrixDigraph A).Adj r a := by
            rw [hr, SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
            exact ⟨har.symm, .inl rfl⟩
          have hadj_rb : (matrixDigraph A).Adj r b := by
            rw [hr, SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
            exact ⟨hbr.symm, .inl rfl⟩
          exact hab (hrp.eq_of_adj hsymm hadj_ra hadj_rb)
        constructor
        · intro hmm
          obtain ⟨hL, M, hM, halt⟩ := isCycleChain_altChain hmm
          have hMmax := mem_maxMatchings_iff.mp hM
          rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax hL halt with h2' | h4
          · match halt_eq : altChain (matrixDigraph A) i j with
            | [a, b] =>
              have ha : a = i := by simpa [halt_eq] using hL.2.2.1
              have hb : b = j := by simpa [halt_eq] using hL.2.2.2.1
              rw [← ha, ← hb]
              exact (List.isChain_cons_cons.mp (halt_eq ▸ hL.2.2.2.2)).1.adj
            | [] | [_] | _ :: _ :: _ :: _ => simp [halt_eq] at h2'
          · exfalso
            obtain ⟨hi_p, hj_p⟩ := hD.isPendant_endpoints_of_length_four_altChain hMmax hL halt h4
            have hir : i ≠ r := fun h ↦ hr_np (h ▸ hi_p)
            have hari : (matrixDigraph A).Adj r i := by
              rw [hr, SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
              exact ⟨hir.symm, .inl rfl⟩
            obtain ⟨z, hz_np, hrz, _, _⟩ :=
              (hD.altChain_pendant_pendant_iff hconn h3 hi_p hari hj_p).mp hmm
            have hzr : z = r := by
              by_contra hne
              exact hz_np (hpend_all z hne)
            exact hrz hzr.symm
        · intro hij
          have hij' : (SimpleGraph.starGraph r).Adj i j := by
            simpa [hr, SimpleGraph.toDigraph_adj] using hij
          have hne := (SimpleGraph.starGraph_adj.mp hij').1
          rcases (SimpleGraph.starGraph_adj.mp hij').2 with hri | hrj
          · subst hri
            exact ((isMaximallyMatchable_comm (matrixDigraph A) i j).mp
              (hD.isMaximallyMatchable_of_pendant hconn h3 (hpend_all j hne.symm) hij))
          · subst hrj
            exact hD.isMaximallyMatchable_of_pendant hconn h3
              (hpend_all i hne) (hsymm.adj_symm hij)
    exact ⟨heq, heq.symm ▸ ⟨r, hr⟩⟩

/-- Every Frucht–Harary `K₁`-corona `G.corona (⊤ : SimpleGraph Unit)` yields a corona digraph. -/
theorem isCoronaDigraph_toDigraph_corona (G : SimpleGraph V) :
    IsCoronaDigraph (G.corona (⊤ : SimpleGraph Unit)).toDigraph := by
  have hp_inr : ∀ p : V × Unit,
      IsPendant (G.corona (⊤ : SimpleGraph Unit)).toDigraph (Sum.inr p) := fun p ↦ by
    rw [(isSimpleSymmetric_toDigraph _).isPendant_iff_existsUnique_adj]
    refine ⟨Sum.inl p.1, by simp [SimpleGraph.toDigraph_adj], fun y hy ↦ ?_⟩
    cases y with
    | inl v =>
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.corona_adj_inr_inl] at hy
      simp [hy]
    | inr q =>
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.corona_adj_inr_inr,
        SimpleGraph.top_adj] at hy
      exact (hy.2 (Subsingleton.elim p.2 q.2)).elim
  refine ⟨isSimpleSymmetric_toDigraph _, fun x hx ↦ ?_⟩
  cases x with
  | inr p => exact (hx (hp_inr p)).elim
  | inl u =>
    refine ⟨Sum.inr (u, ()), ⟨hp_inr (u, ()), by simp [SimpleGraph.toDigraph_adj]⟩, ?_⟩
    rintro y ⟨hy_p, huy⟩
    cases y with
    | inr q =>
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.corona_adj_inl_inr] at huy
      subst huy
      rfl
    | inl v =>
      exfalso
      simp only [SimpleGraph.toDigraph_adj, SimpleGraph.corona_adj_inl_inl] at huy
      have h1 : (G.corona (⊤ : SimpleGraph Unit)).toDigraph.Adj (Sum.inl v) (Sum.inl u) := by
        simpa [SimpleGraph.toDigraph_adj] using huy.symm
      have h2 : (G.corona (⊤ : SimpleGraph Unit)).toDigraph.Adj (Sum.inl v) (Sum.inr (v, ())) := by
        simp [SimpleGraph.toDigraph_adj]
      exact Sum.inl_ne_inr (hy_p.eq_of_adj (isSimpleSymmetric_toDigraph _) h1 h2)

private noncomputable def coronaPartner {D : Digraph V} (hcor : IsCoronaDigraph D) (v : V) : V :=
  by
  classical
  exact if hv : IsPendant D v then ((hcor.1.isPendant_iff_existsUnique_adj.mp hv).exists).choose
    else ((hcor.2 v hv).exists).choose

private lemma coronaPartner_adj {D : Digraph V} (hcor : IsCoronaDigraph D) (v : V) :
    D.Adj v (coronaPartner hcor v) := by
  classical
  by_cases hv : IsPendant D v
  · simp only [coronaPartner, hv, ↓reduceDIte]
    exact ((hcor.1.isPendant_iff_existsUnique_adj.mp hv).exists).choose_spec
  · simp only [coronaPartner, hv, ↓reduceDIte]
    exact ((hcor.2 v hv).exists).choose_spec.2

private lemma coronaPartner_ne {D : Digraph V} (hcor : IsCoronaDigraph D) (v : V) :
    coronaPartner hcor v ≠ v :=
  (hcor.1.ne_of_adj (coronaPartner_adj hcor v)).symm

private lemma coronaPartner_isPendant_of_isNonPendant {D : Digraph V} (hcor : IsCoronaDigraph D)
    {v : V} (hv : IsNonPendant D v) : IsPendant D (coronaPartner hcor v) := by
  classical
  have hv' : ¬ IsPendant D v := hv
  simp only [coronaPartner, hv', ↓reduceDIte]
  exact ((hcor.2 v hv).exists).choose_spec.1

private lemma coronaPartner_eq_of_isPendant {D : Digraph V} (hcor : IsCoronaDigraph D)
    {v w : V} (hv : IsPendant D v) (hvw : D.Adj v w) : coronaPartner hcor v = w :=
  hv.eq_of_adj hcor.1 (coronaPartner_adj hcor v) hvw

private lemma coronaPartner_eq_of_pendant_adj {D : Digraph V} (hcor : IsCoronaDigraph D)
    {v w : V} (hv : IsNonPendant D v) (hw : IsPendant D w) (hvw : D.Adj v w) :
    coronaPartner hcor v = w :=
  (hcor.2 v hv).unique ⟨coronaPartner_isPendant_of_isNonPendant hcor hv, coronaPartner_adj hcor v⟩
    ⟨hw, hvw⟩

private lemma coronaPartner_invol {D : Digraph V} (hcor : IsCoronaDigraph D) (v : V) :
    coronaPartner hcor (coronaPartner hcor v) = v := by
  have hadj : D.Adj (coronaPartner hcor v) v := hcor.1.adj_symm (coronaPartner_adj hcor v)
  by_cases hv : IsPendant D v
  · by_cases hw : IsPendant D (coronaPartner hcor v)
    · exact coronaPartner_eq_of_isPendant hcor hw hadj
    · exact coronaPartner_eq_of_pendant_adj hcor hw hv hadj
  · exact coronaPartner_eq_of_isPendant hcor (coronaPartner_isPendant_of_isNonPendant hcor hv) hadj

private lemma coronaPartner_inj {D : Digraph V} (hcor : IsCoronaDigraph D) :
    Function.Injective (coronaPartner hcor) :=
  Function.Involutive.injective (coronaPartner_invol hcor)

private lemma isPendant_or_isPendant_coronaPartner {D : Digraph V} (hcor : IsCoronaDigraph D)
    (v : V) : IsPendant D v ∨ IsPendant D (coronaPartner hcor v) := by
  by_cases hv : IsPendant D v
  · exact .inl hv
  · exact .inr (coronaPartner_isPendant_of_isNonPendant hcor hv)

private lemma isNonPendant_of_isNonPendant_adj_ne {D : Digraph V} (hcor : IsCoronaDigraph D)
    {u w : V} (hu : IsNonPendant D u) (huw : D.Adj u w) (hne : w ≠ coronaPartner hcor u) :
    IsNonPendant D w := fun hw ↦
  hne (coronaPartner_eq_of_pendant_adj hcor hu hw huw).symm

private lemma exists_nonPendant_adj_of_isNonPendant {D : Digraph V} (hcor : IsCoronaDigraph D)
    {v : V} (hv : IsNonPendant D v) : ∃ z : V, IsNonPendant D z ∧ D.Adj v z := by
  have hex : ∃ z : V, z ≠ coronaPartner hcor v ∧ D.Adj v z := by
    by_contra hnone
    push Not at hnone
    apply hv
    rw [hcor.1.isPendant_iff_existsUnique_adj]
    exact ⟨coronaPartner hcor v, coronaPartner_adj hcor v, fun z hz ↦ by
      by_contra hne; exact hnone z hne hz⟩
  obtain ⟨z, hzne, hvz⟩ := hex
  exact ⟨z, isNonPendant_of_isNonPendant_adj_ne hcor hv hvz hzne, hvz⟩

/-- Every finite corona digraph has a unique maximum matching, and that matching is perfect. -/
theorem IsCoronaDigraph.existsUnique_maxMatchings_isPerfectMatching [Fintype V] [DecidableEq V]
    {D : Digraph V} (hcor : IsCoronaDigraph D) :
    ∃ M₀ : Finset (Sym2 V), maxMatchings D = {M₀} ∧ IsPerfectMatching D M₀ := by
  classical
  let σ := coronaPartner hcor
  let M₀ : Finset (Sym2 V) := Finset.univ.image fun v ↦ s(v, σ v)
  have hpair_eq : ∀ {u v x : V}, x ∈ s(u, σ u) → x ∈ s(v, σ v) → s(u, σ u) = s(v, σ v) := by
    intro u v x hxu hxv
    have hx : ∀ w : V, x ∈ s(w, σ w) → s(w, σ w) = s(x, σ x) := by
      intro w hxw
      rcases Sym2.mem_iff.mp hxw with rfl | rfl
      · rfl
      · rw [show σ (σ w) = w from coronaPartner_invol hcor w, Sym2.eq_swap]
    exact (hx u hxu).trans (hx v hxv).symm
  have hM₀_cyc : IsCycleMatching D M₀ := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ ↦ ?_⟩
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact hcor.1.isTwoCycle_mk_iff.mpr (coronaPartner_adj hcor v)
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he₂
      exact hne (hpair_eq hx₁ hx₂)
  have hM₀_perf : IsPerfectMatching D M₀ :=
    ⟨hM₀_cyc, fun v ↦ ⟨s(v, σ v), Finset.mem_image_of_mem _ (Finset.mem_univ v),
      Sym2.mem_mk_left v (σ v)⟩⟩
  have hM₀_max : IsMaximumMatching D M₀ := hM₀_perf.isMaximumMatching
  refine ⟨M₀, ?_, hM₀_perf⟩
  ext M
  rw [Finset.mem_singleton]
  constructor
  · intro hM
    have hMmax := mem_maxMatchings_iff.mp hM
    have hcard_eq : M.card = M₀.card := hMmax.card_eq hM₀_max
    have hM_perf : IsPerfectMatching D M :=
      (hMmax.1.isPerfectMatching_iff_two_mul_card_eq).mpr
        (by rw [hcard_eq, hM₀_perf.two_mul_card_eq])
    have hp_mem : ∀ p : V, IsPendant D p → s(p, σ p) ∈ M := by
      intro p hp
      obtain ⟨q, hqp⟩ := isVertexMatched_iff_exists_partner.mp (hM_perf.2 p)
      have hq_eq : σ p = q := coronaPartner_eq_of_isPendant hcor hp (hMmax.1.isTwoCycle hqp).adj
      rwa [hq_eq]
    have hsub : M₀ ⊆ M := by
      intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      rcases isPendant_or_isPendant_coronaPartner hcor v with hv | hsv
      · exact hp_mem v hv
      · have hswap : s(v, σ v) = s(σ v, σ (σ v)) := by
          rw [show σ (σ v) = v from coronaPartner_invol hcor v, Sym2.eq_swap]
        rw [hswap]
        exact hp_mem (σ v) hsv
    exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
  · rintro rfl
    exact mem_maxMatchings_iff.mpr hM₀_max

/-- Over any commutative domain `R`, if `D(A)` is a corona digraph, then `deltaMatrix A ≠ 0`. -/
theorem IsCoronaDigraph.deltaMatrix_ne_zero {R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [IsDomain R] {A : Matrix V V R} (hcor : IsCoronaDigraph (matrixDigraph A)) :
    deltaMatrix A ≠ 0 := by
  obtain ⟨M₀, hM₀, hperf⟩ := hcor.existsUnique_maxMatchings_isPerfectMatching
  rw [deltaMatrix_def, hM₀, Finset.sum_singleton, matchingProd_def]
  refine Finset.prod_ne_zero_iff.mpr fun e he ↦ ?_
  rcases e with ⟨u, v⟩
  have hcyc := hperf.1.isTwoCycle he
  rw [sym2CycleProd_mk]
  exact mul_ne_zero hcyc.adj hcyc.adj_symm

/-- Over any field `F`, when `D(A)` is a corona digraph (even without strong connectivity), `A` is
nonsingular, `drazinInverse A = A⁻¹`, and `matrixDigraph (drazinInverse A)` is a corona digraph.
-/
theorem IsCoronaDigraph.isUnit_and_drazinInverse_eq_inv [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hcor : IsCoronaDigraph (matrixDigraph A)) :
    IsUnit A.det ∧ drazinInverse A = A⁻¹ ∧ IsCoronaDigraph (matrixDigraph (drazinInverse A)) := by
  classical
  let D := matrixDigraph A
  let σ := coronaPartner hcor
  have hσ_invol : ∀ v : V, σ (σ v) = v := coronaPartner_invol hcor
  have hσ_inj : Function.Injective σ := coronaPartner_inj hcor
  have hA_partner : ∀ v : V, A v (σ v) ≠ 0 := fun v ↦ coronaPartner_adj hcor v
  have hA_partner_rev : ∀ v : V, A (σ v) v ≠ 0 := fun v ↦
    hcor.1.adj_symm (coronaPartner_adj hcor v)
  have hA_self : ∀ v : V, A v v = 0 := fun v ↦ by
    by_contra hne; exact hcor.1.isLoopless v hne
  let B : Matrix V V F := Matrix.of fun u v ↦
    if v = σ u then (A (σ u) u)⁻¹
    else if IsPendant D u ∧ IsPendant D v then -((A (σ u) u)⁻¹ * A (σ u) (σ v) * (A v (σ v))⁻¹)
    else 0
  have hB_apply : ∀ u v : V, B u v =
      if v = σ u then (A (σ u) u)⁻¹
      else if IsPendant D u ∧ IsPendant D v then -((A (σ u) u)⁻¹ * A (σ u) (σ v) * (A v (σ v))⁻¹)
      else 0 := fun _ _ ↦ rfl
  have hB_partner : ∀ u : V, B u (σ u) = (A (σ u) u)⁻¹ := fun u ↦ by simp [hB_apply]
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : IsPendant D i
    · have hother : ∀ k ∈ Finset.univ, k ≠ σ i → A i k * B k j = 0 := fun k _ hne ↦ by
        have hAik : A i k = 0 := by
          by_contra h0
          exact hne (coronaPartner_eq_of_isPendant hcor hi h0).symm
        rw [hAik, zero_mul]
      rw [Finset.sum_eq_single (σ i) hother (fun h ↦ (h (Finset.mem_univ _)).elim)]
      by_cases hij : i = j
      · subst hij
        have hBij : B (σ i) i = (A i (σ i))⁻¹ := by
          simpa [σ, hσ_invol i] using hB_partner (σ i)
        rw [hBij, mul_inv_cancel₀ (hA_partner i)]
        simp
      · have hne_sig : j ≠ σ (σ i) := by rw [hσ_invol]; exact Ne.symm hij
        have hA_zero : A i (σ j) = 0 := by
          by_contra h0
          have heq : σ j = σ i := (coronaPartner_eq_of_isPendant hcor hi h0).symm
          exact hij (hσ_inj heq).symm
        have hB_zero : B (σ i) j = 0 := by
          simp only [hB_apply, hne_sig, ↓reduceIte]
          split_ifs with hcond
          · simp [hσ_invol i, hA_zero]
          · rfl
        simp [hB_zero, hij]
    · have hi_np : IsNonPendant D i := hi
      by_cases hij : i = j
      · subst hij
        have hother : ∀ k ∈ Finset.univ, k ≠ σ i → A i k * B k i = 0 := fun k _ hne ↦ by
          by_cases hk : IsPendant D k
          · have hAik : A i k = 0 := by
              by_contra h0
              exact hne (coronaPartner_eq_of_pendant_adj hcor hi_np hk h0).symm
            rw [hAik, zero_mul]
          · have hne' : i ≠ σ k := fun h ↦ hne (by rw [h, hσ_invol])
            have hBki : B k i = 0 := by simp [hB_apply, hne', hk]
            rw [hBki, mul_zero]
        rw [Finset.sum_eq_single (σ i) hother (fun h ↦ (h (Finset.mem_univ _)).elim)]
        have hBsi : B (σ i) i = (A i (σ i))⁻¹ := by
          simpa [σ, hσ_invol i] using hB_partner (σ i)
        simp [hBsi, mul_inv_cancel₀ (hA_partner i)]
      · have hσ_ne : σ i ≠ σ j := fun h ↦ hij (hσ_inj h)
        have hother : ∀ k ∈ Finset.univ, k ∉ ({σ i, σ j} : Finset V) → A i k * B k j = 0 := by
          intro k _ hk_not
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          by_cases hk : IsPendant D k
          · have hAik : A i k = 0 := by
              by_contra h0
              exact hk_not.1 (coronaPartner_eq_of_pendant_adj hcor hi_np hk h0).symm
            rw [hAik, zero_mul]
          · have hne' : j ≠ σ k := fun h ↦ hk_not.2 (by rw [h, hσ_invol])
            have hBkj : B k j = 0 := by simp [hB_apply, hne', hk]
            rw [hBkj, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ {σ i, σ j}) hother, Finset.sum_pair hσ_ne]
        have hBsj : B (σ j) j = (A j (σ j))⁻¹ := by
          simpa [σ, hσ_invol j] using hB_partner (σ j)
        have hne_ji : j ≠ i := Ne.symm hij
        by_cases hj : IsPendant D j
        · have hsi_p : IsPendant D (σ i) := coronaPartner_isPendant_of_isNonPendant hcor hi_np
          have hBsi : B (σ i) j = -((A i (σ i))⁻¹ * A i (σ j) * (A j (σ j))⁻¹) := by
            simp only [hB_apply, hσ_invol i, hne_ji, hsi_p, hj, and_self, ↓reduceIte]
          simp only [hBsi, hBsj, hij, ↓reduceIte]
          have hcancel : A i (σ i) * -((A i (σ i))⁻¹ * A i (σ j) * (A j (σ j))⁻¹) =
              -(A i (σ j) * (A j (σ j))⁻¹) := by
            rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hA_partner i), one_mul]
          rw [hcancel, neg_add_cancel]
        · have hj_np : IsNonPendant D j := hj
          have hBsi : B (σ i) j = 0 := by simp [hB_apply, hσ_invol i, hne_ji, hj]
          have hsj_p : IsPendant D (σ j) := coronaPartner_isPendant_of_isNonPendant hcor hj_np
          have hA_zero : A i (σ j) = 0 := by
            by_contra h0
            exact hσ_ne (coronaPartner_eq_of_pendant_adj hcor hi_np hsj_p h0)
          simp [hBsi, hA_zero, hij]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hunit : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hdet_u : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hinv : B = A⁻¹ := (Matrix.inv_eq_right_inv hAB).symm
  have hdi : drazinInverse A = A⁻¹ := by
    rw [← hinv]
    exact (Matrix.eq_drazinInverse_of_group_inverse
      (by rw [hAB, Matrix.one_mul]) (by rw [hBA, Matrix.one_mul]) (hAB.trans hBA.symm)).symm
  let D' := matrixDigraph B
  have hD'_adj : ∀ u v : V, D'.Adj u v ↔ B u v ≠ 0 := fun u v ↦ matrixDigraph_adj B u v
  have hD'_loopless : D'.IsLoopless := fun i hii ↦ by
    rw [hD'_adj, hB_apply] at hii
    have hne : i ≠ σ i := (coronaPartner_ne hcor i).symm
    simp only [hne, ↓reduceIte] at hii
    split_ifs at hii with hcond
    · exact hii (by simp [hA_self (σ i)])
    · exact hii rfl
  have hD'_symm : D'.IsSymmetric := fun i j hij ↦ by
    rw [hD'_adj, hB_apply] at hij ⊢
    by_cases hjsi : j = σ i
    · have hisj : i = σ j := by rw [hjsi, hσ_invol]
      simp only [hisj, ↓reduceIte]
      exact inv_ne_zero (hA_partner_rev j)
    · have hisj : i ≠ σ j := fun h ↦ hjsi (by rw [h, hσ_invol])
      simp only [hjsi, ↓reduceIte] at hij
      split_ifs at hij with hcond
      · simp only [hisj, hcond.2, hcond.1, and_self, ↓reduceIte]
        simp only [ne_eq, neg_eq_zero, mul_eq_zero, inv_eq_zero, not_or] at hij ⊢
        exact ⟨⟨hA_partner_rev j, hcor.1.adj_symm hij.1.2⟩, hA_partner i⟩
      · exact (hij rfl).elim
  have hD'_ss : IsSimpleSymmetric D' := ⟨hD'_loopless, hD'_symm⟩
  have hD'_nonPendant_iff : ∀ v : V, IsNonPendant D' v ↔ IsPendant D v ∧ IsNonPendant D (σ v) := by
    intro v
    constructor
    · intro hv_np'
      by_contra hnot
      apply hv_np'
      rw [hD'_ss.isPendant_iff_existsUnique_adj]
      refine ⟨σ v, ?_, fun w hvw ↦ ?_⟩
      · dsimp only
        rw [hD'_adj, hB_partner v]
        exact inv_ne_zero (hA_partner_rev v)
      · by_contra hne
        dsimp only at hvw
        rw [hD'_adj, hB_apply] at hvw
        simp only [hne, ↓reduceIte] at hvw
        split_ifs at hvw with hcond
        · have hsv_p : IsPendant D (σ v) := by
            by_contra hsv_np
            exact hnot ⟨hcond.1, hsv_np⟩
          have hA0 : A (σ v) (σ w) = 0 := by
            by_contra h0
            have hsw : σ (σ v) = σ w := coronaPartner_eq_of_isPendant hcor hsv_p h0
            rw [hσ_invol] at hsw
            exact hne (by rw [hsw, hσ_invol])
          exact hvw (by simp [hA0])
        · exact hvw rfl
    · rintro ⟨hv_p, hsv_np⟩
      obtain ⟨z, hz_np, hvz⟩ := exists_nonPendant_adj_of_isNonPendant hcor hsv_np
      let w := σ z
      have hw_p : IsPendant D w := coronaPartner_isPendant_of_isNonPendant hcor hz_np
      have hsw : σ w = z := hσ_invol z
      have hvz' : A (σ v) (σ w) ≠ 0 := by rwa [hsw]
      have hw_ne : w ≠ σ v := fun h ↦ hz_np (by rw [← hsw, h, hσ_invol]; exact hv_p)
      have hvw_adj' : D'.Adj v w := by
        rw [hD'_adj, hB_apply]
        simp only [hw_ne, hv_p, hw_p, and_self, ↓reduceIte]
        exact neg_ne_zero.mpr (mul_ne_zero
          (mul_ne_zero (inv_ne_zero (hA_partner_rev v)) hvz') (inv_ne_zero (hA_partner w)))
      have hvsv_adj' : D'.Adj v (σ v) := by
        rw [hD'_adj, hB_partner v]
        exact inv_ne_zero (hA_partner_rev v)
      intro hv_p'
      exact hw_ne (hv_p'.eq_of_adj hD'_ss hvw_adj' hvsv_adj')
  have hcor'_B : IsCoronaDigraph D' := by
    refine ⟨hD'_ss, fun v hv_np' ↦ ?_⟩
    obtain ⟨hv_p, hsv_np⟩ := (hD'_nonPendant_iff v).mp hv_np'
    have hsv_p' : IsPendant D' (σ v) := by
      by_contra hsv_np'
      exact hsv_np ((hD'_nonPendant_iff (σ v)).mp hsv_np').1
    have hvsv_adj' : D'.Adj v (σ v) := by
      rw [hD'_adj, hB_partner v]
      exact inv_ne_zero (hA_partner_rev v)
    refine ⟨σ v, ⟨hsv_p', hvsv_adj'⟩, fun w ⟨hw_p', hvw_adj'⟩ ↦ ?_⟩
    by_contra hw_ne
    have hBvw : B v w ≠ 0 := hvw_adj'
    rw [hB_apply] at hBvw
    simp only [hw_ne, ↓reduceIte] at hBvw
    split_ifs at hBvw with hcond
    · have hA_adj : D.Adj (σ v) (σ w) := fun h0 ↦ hBvw (by simp [h0])
      have hsw_ne_sv : σ w ≠ σ (σ v) := fun h ↦ hw_ne (hσ_inj h)
      have hsw_np : IsNonPendant D (σ w) :=
        isNonPendant_of_isNonPendant_adj_ne hcor hsv_np hA_adj hsw_ne_sv
      exact ((hD'_nonPendant_iff w).mpr ⟨hcond.2, hsw_np⟩) hw_p'
    · exact hBvw rfl
  have hcor' : IsCoronaDigraph (matrixDigraph (drazinInverse A)) := by
    rw [hdi, ← hinv]
    exact hcor'_B
  exact ⟨hdet_u, hdi, hcor'⟩

/-- Over any field `F`, if `D(A)` is a corona digraph (even without strong connectivity), then
`D(drazinInverse A)` is a corona digraph. -/
theorem IsCoronaDigraph.matrixDigraph_drazinInverse [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hcor : IsCoronaDigraph (matrixDigraph A)) :
    IsCoronaDigraph (matrixDigraph (drazinInverse A)) :=
  (hcor.isUnit_and_drazinInverse_eq_inv).2.2

end StarAndCorona

/-! ### 4. Main Classification Theorem (Theorem 1.5) -/

section MainTheorem

variable {V F : Type*}

private lemma isStarTreeDigraph_of_card_eq_two [Fintype V] {D : Digraph V}
    (hD : IsSimpleSymmetric D) (hconn : D.IsStronglyConnected) (h2 : Fintype.card V = 2) :
    IsStarTreeDigraph D := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine ⟨r, ?_⟩
  ext u v
  rw [SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
  constructor
  · intro huv
    have hun : u ≠ v := hD.ne_of_adj huv
    have hex : ∀ x : V, x = u ∨ x = v := fun x ↦ by
      have huniv : (Finset.univ : Finset V) = {u, v} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_pair hun, Finset.card_univ, h2])).symm
      have hx : x ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ x
      simpa using hx
    rcases hex r with rfl | rfl
    · exact ⟨hun, .inl rfl⟩
    · exact ⟨hun, .inr rfl⟩
  · intro huv
    rcases huv.2 with rfl | rfl
    · exact (hD.card_eq_two_structure hconn h2 u v huv.1).1
    · exact (hD.card_eq_two_structure hconn h2 u v huv.1).1

private lemma exists_common_pendant_nonPendant_of_not_corona_not_star [Fintype V]
    {D : Digraph V} (hD : IsClassD D) (hconn : D.IsStronglyConnected)
    (hnot_cor : ¬ IsCoronaDigraph D) (hnot_star : ¬ IsStarTreeDigraph D) :
    3 ≤ Fintype.card V ∧
      ∃ i j : V, IsNonPendant D i ∧ IsNonPendant D j ∧ i ≠ j ∧ D.Adj i j ∧
        ∃ p₁ p₂ : V, p₁ ≠ p₂ ∧ p₁ ∈ pendantNeighbors D i ∧ p₂ ∈ pendantNeighbors D i := by
  classical
  have h1 : Fintype.card V ≠ 1 := by
    intro hc1
    obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hc1
    have hvp : IsNonPendant D v := by
      rintro ⟨j, hj, _⟩
      exact hj.ne (hv j).symm
    obtain ⟨p, hp, _⟩ := hD.exists_pendant_adj hvp
    exact hvp (hv p ▸ hp)
  have h3 : 3 ≤ Fintype.card V := by
    by_contra hle2
    have hle : Fintype.card V ≤ 2 := by omega
    by_cases hc0 : Fintype.card V = 0
    · apply hnot_cor
      have he : IsEmpty V := Fintype.card_eq_zero_iff.mp hc0
      exact ⟨hD.isSimpleSymmetric, fun i ↦ he.elim i⟩
    · have hc2 : Fintype.card V = 2 := by omega
      exact hnot_star (isStarTreeDigraph_of_card_eq_two hD.isSimpleSymmetric hconn hc2)
  refine ⟨h3, ?_⟩
  have hnot_unique : ∃ i : V, IsNonPendant D i ∧ ∃ p₁ p₂ : V,
      p₁ ≠ p₂ ∧ p₁ ∈ pendantNeighbors D i ∧ p₂ ∈ pendantNeighbors D i := by
    by_contra hnone
    push Not at hnone
    apply hnot_cor
    refine ⟨hD.isSimpleSymmetric, fun i hi ↦ ?_⟩
    obtain ⟨p, hp, hip⟩ := hD.exists_pendant_adj hi
    refine ⟨p, ⟨hp, hip⟩, fun q ⟨hq, hiq⟩ ↦ ?_⟩
    by_contra hqp
    exact hnone i hi q p hqp (mem_pendantNeighbors_iff.mpr ⟨hq, hiq⟩)
      (mem_pendantNeighbors_iff.mpr ⟨hp, hip⟩)
  obtain ⟨i, hi_np, p₁, p₂, hp12, hp₁_mem, hp₂_mem⟩ := hnot_unique
  have hcard_np : 2 ≤ (nonPendantFinset D).card := by
    by_contra hlt
    have hle1 : (nonPendantFinset D).card ≤ 1 := by omega
    have hiQ : i ∈ nonPendantFinset D := mem_nonPendantFinset_iff.mpr hi_np
    have hQ_eq : nonPendantFinset D = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hiQ, fun x hx ↦ Finset.card_le_one.mp hle1 x hx i hiQ⟩
    have hall_adj : ∀ x : V, x ≠ i → D.Adj i x := by
      intro x hxi
      have hx_not_Q : x ∉ nonPendantFinset D := by rw [hQ_eq]; simpa using hxi
      have hx_p : IsPendant D x := by
        have : ¬ IsNonPendant D x := fun h ↦ hx_not_Q (mem_nonPendantFinset_iff.mpr h)
        rwa [isNonPendant_iff, not_not] at this
      obtain ⟨q, hxq, _⟩ := hx_p.existsUnique
      have hq_np : IsNonPendant D q := fun hq ↦
        hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hx_p hq hxq.adj
      have hqQ : q ∈ nonPendantFinset D := mem_nonPendantFinset_iff.mpr hq_np
      rw [hQ_eq, Finset.mem_singleton] at hqQ
      subst hqQ
      exact hxq.adj_symm
    apply hnot_star
    refine ⟨i, ?_⟩
    ext u v
    rw [SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
    constructor
    · intro huv
      have hne : u ≠ v := hD.isSimpleSymmetric.ne_of_adj huv
      by_cases hui : u = i
      · exact ⟨hne, .inl hui⟩
      · by_cases hvi : v = i
        · exact ⟨hne, .inr hvi⟩
        · exfalso
          have hu_not_Q : u ∉ nonPendantFinset D := by rw [hQ_eq]; simpa using hui
          have hu_p : IsPendant D u := by
            have : ¬ IsNonPendant D u := fun h ↦ hu_not_Q (mem_nonPendantFinset_iff.mpr h)
            rwa [isNonPendant_iff, not_not] at this
          exact hvi (hu_p.eq_of_adj hD.isSimpleSymmetric huv (hD.isSymmetric (hall_adj u hui)))
    · intro huv
      rcases huv.2 with rfl | rfl
      · exact hall_adj v huv.1.symm
      · exact hD.isSymmetric (hall_adj u huv.1)
  obtain ⟨r, hrQ, hri⟩ := Finset.exists_mem_ne hcard_np i
  have hr_np : IsNonPendant D r := mem_nonPendantFinset_iff.mp hrQ
  have hreach : Relation.ReflTransGen D.Adj i r := hconn i r
  have hex_step : ∃ j : V, IsNonPendant D j ∧ i ≠ j ∧ D.Adj i j := by
    have hinv : ∀ {y : V}, Relation.ReflTransGen D.Adj i y →
        y = i ∨ (IsPendant D y ∧ D.Adj i y) ∨
          (∃ j : V, IsNonPendant D j ∧ i ≠ j ∧ D.Adj i j) := by
      intro y hiy
      induction hiy with
      | refl => exact .inl rfl
      | @tail x y _ hxy ih =>
        rcases ih with rfl | ⟨hx_p, hix⟩ | hex
        · by_cases hy_np : IsNonPendant D y
          · exact .inr (.inr ⟨y, hy_np, hD.isSimpleSymmetric.ne_of_adj hxy, hxy⟩)
          · have hy_p : IsPendant D y := by rwa [isNonPendant_iff, not_not] at hy_np
            exact .inr (.inl ⟨hy_p, hxy⟩)
        · have hyi : y = i := hx_p.eq_of_adj hD.isSimpleSymmetric hxy (hD.isSymmetric hix)
          exact .inl hyi
        · exact .inr (.inr hex)
    rcases hinv hreach with rfl | ⟨hr_p, _⟩ | hex
    · exact (hri rfl).elim
    · exact (hr_np hr_p).elim
    · exact hex
  obtain ⟨j, hj_np, hij, hij_adj⟩ := hex_step
  exact ⟨i, j, hi_np, hj_np, hij, hij_adj, p₁, p₂, hp12, hp₁_mem, hp₂_mem⟩

private lemma isClassD_of_starTreeDigraph [Fintype V] {D : Digraph V}
    (hstar : IsStarTreeDigraph D) (hcard : Fintype.card V ≠ 1) : IsClassD D := by
  classical
  have htree := hstar.isTreeDigraph
  have hsymm := htree.isSimpleSymmetric
  rw [isClassD_iff]
  refine ⟨hsymm, fun i hi ↦ ?_⟩
  obtain ⟨r, hr⟩ := hstar
  by_cases hir : i = r
  · subst hir
    have h2 : 2 ≤ Fintype.card V := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
      omega
    obtain ⟨p, hpi⟩ := Fintype.exists_ne_of_one_lt_card h2 i
    refine ⟨p, ?_, ?_⟩
    · rw [hr]; exact pendant_of_starGraph_ne hpi
    · rw [hr, SimpleGraph.toDigraph_adj, SimpleGraph.starGraph_adj]
      exact ⟨hpi.symm, .inl rfl⟩
  · exfalso
    exact hi (hr ▸ pendant_of_starGraph_ne hir)

/-- Over any field `F`, let `A` be a matrix with strongly connected digraph `D(A) ∈ \mathcal{D}`
and `deltaMatrix A ≠ 0`. Then `D(drazinInverse A) ∈ \mathcal{D}` if and only if `D(A)` is a
corona digraph or a star tree digraph. -/
theorem IsClassD.matrixDigraph_drazinInverse_isClassD_iff [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0) :
    IsClassD (matrixDigraph (drazinInverse A)) ↔
      IsCoronaDigraph (matrixDigraph A) ∨ IsStarTreeDigraph (matrixDigraph A) := by
  constructor
  · intro hD'
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨h3, i, j, hi_np, hj_np, hij, hij_adj, p₁, p₂, hp12, hp₁_mem, hp₂_mem⟩ :=
      exists_common_pendant_nonPendant_of_not_corona_not_star hD hconn hneither.1 hneither.2
    let D := matrixDigraph A
    let D' := matrixDigraph (drazinInverse A)
    have hD'_ss : IsSimpleSymmetric D' :=
      (hD.isSimpleSymmetric_matrixDigraph_drazinInverse hconn hdelta).1
    have hp₁' := mem_pendantNeighbors_iff.mp hp₁_mem
    have hp₂' := mem_pendantNeighbors_iff.mp hp₂_mem
    have hi_adj_p1 : D'.Adj i p₁ := (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr
      ((isMaximallyMatchable_comm D i p₁).mp (hD.isMaximallyMatchable_of_pendant hconn h3 hp₁'.1
        hp₁'.2))
    have hi_adj_p2 : D'.Adj i p₂ := (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr
      ((isMaximallyMatchable_comm D i p₂).mp (hD.isMaximallyMatchable_of_pendant hconn h3 hp₂'.1
        hp₂'.2))
    have hi_np' : IsNonPendant D' i := by
      intro hip
      exact hp12 (hip.eq_of_adj hD'_ss hi_adj_p1 hi_adj_p2)
    obtain ⟨k, hk_p', hik'⟩ := hD'.exists_pendant_adj hi_np'
    have hik_mm : IsMaximallyMatchable D i k :=
      (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mp hik'
    have hk_in_Np : k ∈ pendantNeighbors D i := by
      by_cases hk_p : IsPendant D k
      · obtain ⟨q, hkq, _⟩ := hk_p.existsUnique
        by_cases hqi : q = i
        · subst hqi; exact mem_pendantNeighbors_iff.mpr ⟨hk_p, hkq.adj_symm⟩
        · exfalso
          exact hD.not_isMaximallyMatchable_pendant_nonPendant_ne hk_p hkq.adj hi_np
            (Ne.symm hqi) ((isMaximallyMatchable_comm D k i).mp hik_mm)
      · exfalso
        exact hD.not_isMaximallyMatchable_of_isNonPendant hi_np hk_p hik_mm
    have hk_mem' := mem_pendantNeighbors_iff.mp hk_in_Np
    obtain ⟨j_tilde, hj_tilde_p, hjj_tilde⟩ := hD.exists_pendant_adj hj_np
    obtain ⟨hL, M, hM, halt⟩ := hD.isMaximallyMatchable_pendant_four hconn h3 hk_mem'.1 hk_mem'.2
      hj_tilde_p hjj_tilde hij hij_adj
    have hkj_tilde_adj' : D'.Adj k j_tilde :=
      (hD.matrixDigraph_drazinInverse_adj_iff hconn hdelta).mpr
        ⟨M, mem_matchingChainMatchings_iff.mpr ⟨hM, [k, i, j, j_tilde], hL, halt⟩⟩
    have hki_adj' : D'.Adj k i := hD'_ss.adj_symm hik'
    have hj_tilde_eq_i : j_tilde = i := hk_p'.eq_of_adj hD'_ss hkj_tilde_adj' hki_adj'
    exact hi_np (hj_tilde_eq_i ▸ hj_tilde_p)
  · rintro (hcor | hstar)
    · exact (hcor.matrixDigraph_drazinInverse).isClassD
    · exact isClassD_of_starTreeDigraph (hstar.matrixDigraph_drazinInverse hdelta).2 hD.card_ne_one

end MainTheorem

end Papers.arxiv_2312_08691
