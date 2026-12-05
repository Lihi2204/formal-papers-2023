module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10377.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Word-Representability for `n = 2` and Bipartiteness of Monotone Gap-Word Subgraphs

This module formalizes Sections 4.1 and 4.2 of Sumin Huang, Sergey Kitaev, and Artem Pyatkin,
"An embedding technique in the study of word-representabiliy of graphs" (`arXiv:2312.10377v1`),
under standard Lean axioms:

1. **Positive `n = 2` word-representability bound
   (`subSimplifiedDeBruijnGraph_two_isWordRepresentable`)**:
   Whenever `k ≤ 3 * m`, the gap-word graph $S_m(2, k)$ admits an acyclic lexicographical
   orientation with no directed path of length `3`, hence is semi-transitively orientable and
   word-representable.
2. **Triangle-freeness of $S^<_m(n, k)$ and $S^>_m(n, k)$**:
   For `1 ≤ m` and `2 ≤ n`, both `incSimplifiedDeBruijnGraph m n k` and
   `decSimplifiedDeBruijnGraph m n k` are triangle-free (`CliqueFree 3`). Concrete counterexamples
   show that both `1 ≤ m` and `2 ≤ n` are necessary.
3. **Word clusters and cluster graphs**:
   `wordCluster`, `IsNonTrivialCluster`, `clusterGraph`, the subgraph homomorphism
   `clusterGraphHom` into `subSimplifiedDeBruijnGraph m (n - 1) k` for `2 ≤ n`, and an explicit
   verification of the four-word cluster-graph example `A = {0123, 1234, 2123, 2345}`.
4. **Bipartiteness of $S^<_m(n, k)$ and $S^>_m(n, k)$**:
   `isBipartite_incSimplifiedDeBruijnGraph_two_four_mul` (the $n = 2$ base case $S^<_m(2, 4m)$ via
   chordless shortest odd cycles), the general inductive theorem
   `isBipartite_incSimplifiedDeBruijnGraph` for `2 ≤ n` and `k ≤ 2 * m * n`, its reversal
   counterpart `isBipartite_decSimplifiedDeBruijnGraph`, and the sharpness witnesses
   `not_isBipartite_incSimplifiedDeBruijnGraph_1_2_5` and
   `not_isBipartite_incSimplifiedDeBruijnGraph_1_3_7`.

## Main declarations

- `subSimplifiedDeBruijnGraph_two_isWordRepresentable`
- `incSimplifiedDeBruijnGraph_cliqueFree_three`, `decSimplifiedDeBruijnGraph_cliqueFree_three`
- `wordCluster`, `wordCluster_def`, `mem_wordCluster`, `IsNonTrivialCluster`,
  `isNonTrivialCluster_def`, `isNonTrivialCluster_iff`, `clusterGraph`, `clusterGraph_def`,
  `clusterGraph_adj`, `clusterGraphHom`, `clusterGraphHom_injective`,
  `clusterGraph_example_witness`
- `isBipartite_incSimplifiedDeBruijnGraph_two_four_mul`,
  `isBipartite_incSimplifiedDeBruijnGraph_two`, `isBipartite_incSimplifiedDeBruijnGraph`,
  `isBipartite_decSimplifiedDeBruijnGraph`
- `not_isBipartite_incSimplifiedDeBruijnGraph_1_2_5`,
  `not_isBipartite_incSimplifiedDeBruijnGraph_1_3_7`,
  `not_cliqueFree_three_incSimplifiedDeBruijnGraph_zero_two_three`,
  `not_cliqueFree_three_incSimplifiedDeBruijnGraph_one_one_three`,
  `not_isBipartite_incSimplifiedDeBruijnGraph_2_1_4`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 4.1 (`S_m(2, k)` for `k ≤ 3m`): `subSimplifiedDeBruijnGraph_two_isWordRepresentable`.
- Section 4.2 (triangle-freeness claim, standing `m ≥ 1` and `n ≥ 2`):
  `incSimplifiedDeBruijnGraph_cliqueFree_three`, `decSimplifiedDeBruijnGraph_cliqueFree_three`.
- Section 4.2 (clusters and cluster graph): `wordCluster`, `IsNonTrivialCluster`, `clusterGraph`,
  `clusterGraphHom`, `clusterGraph_example_witness`.
- Section 4.2 (`\label{lem2<}`): `isBipartite_incSimplifiedDeBruijnGraph_two_four_mul`,
  `isBipartite_incSimplifiedDeBruijnGraph_two`.
- Section 4.2 (`\label{lem<}`): `isBipartite_incSimplifiedDeBruijnGraph`,
  `isBipartite_decSimplifiedDeBruijnGraph`.
- Section 4.2 (Remark): `not_isBipartite_incSimplifiedDeBruijnGraph_1_2_5`,
  `not_isBipartite_incSimplifiedDeBruijnGraph_1_3_7`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Positive `n = 2` Word-Representability Bound -/

section LengthTwoWordRepresentable

private def gapTwoFst {m k : ℕ} (u : GapWordVertex m 2 k) : ℕ :=
  (u.1.val[0]'(by simp)).val

private def gapTwoSnd {m k : ℕ} (u : GapWordVertex m 2 k) : ℕ :=
  (u.1.val[1]'(by simp)).val

private lemma gapTwo_ext {m k : ℕ} {u v : GapWordVertex m 2 k}
    (h0 : gapTwoFst u = gapTwoFst v) (h1 : gapTwoSnd u = gapTwoSnd v) : u = v := by
  ext1; ext1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi2 : i < 2 := by simpa using hi
  apply Fin.ext
  interval_cases i
  · exact h0
  · exact h1

private lemma gapTwo_snd_eq_fst_of_deBruijnAdj {m k : ℕ} {u v : GapWordVertex m 2 k}
    (h : DeBruijnAdj u.1 v.1) : gapTwoSnd u = gapTwoFst v := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ 2)] at h
  have h0 := congrArg (fun l : List (Fin k) ↦ l[0]?) h
  have hu1 : (u.1.val.drop 1)[0]? = some (u.1.val[1]'(by simp)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp)]
  have hv0 : (v.1.val.take 1)[0]? = some (v.1.val[0]'(by simp)) := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp)]
  rw [hu1, hv0, Option.some.injEq] at h0
  exact congrArg Fin.val h0

private lemma gapTwo_fst_add_le_of_lex {m k : ℕ} (hk : k ≤ 3 * m) {u v : GapWordVertex m 2 k}
    (hadj : (subSimplifiedDeBruijnGraph m 2 k).Adj u v)
    (hlex : gapTwoFst u < gapTwoFst v ∨ (gapTwoFst u = gapTwoFst v ∧ gapTwoSnd u < gapTwoSnd v)) :
    gapTwoFst u + m ≤ gapTwoFst v := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (u.1.val[0]'(by simp)).isLt
  have hm : 1 ≤ m := by omega
  have hle : gapTwoFst u ≤ gapTwoFst v := by omega
  rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
  rcases hadj.2 with huv | hvu
  · have hEq : gapTwoSnd u = gapTwoFst v := gapTwo_snd_eq_fst_of_deBruijnAdj huv
    have hgap := (isGapWord_iff.mp u.2) 0 (by simp)
    change gapTwoFst u + m ≤ gapTwoSnd u ∨ gapTwoSnd u + m ≤ gapTwoFst u at hgap
    omega
  · have hEq : gapTwoSnd v = gapTwoFst u := gapTwo_snd_eq_fst_of_deBruijnAdj hvu
    have hgap := (isGapWord_iff.mp v.2) 0 (by simp)
    change gapTwoFst v + m ≤ gapTwoSnd v ∨ gapTwoSnd v + m ≤ gapTwoFst v at hgap
    omega

/-- If `k ≤ 3 * m`, then the gap-word graph $S_m(2, k)$ is word-representable. -/
theorem subSimplifiedDeBruijnGraph_two_isWordRepresentable {m k : ℕ} (hk : k ≤ 3 * m) :
    (subSimplifiedDeBruijnGraph m 2 k).IsWordRepresentable := by
  let D : Digraph (GapWordVertex m 2 k) :=
    ⟨fun u v ↦ (subSimplifiedDeBruijnGraph m 2 k).Adj u v ∧
      (gapTwoFst u < gapTwoFst v ∨ (gapTwoFst u = gapTwoFst v ∧ gapTwoSnd u < gapTwoSnd v))⟩
  have hD : D.IsOrientationOf (subSimplifiedDeBruijnGraph m 2 k) := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, D]
      rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      omega
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, D]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
      have hne : u ≠ v := (subSimplifiedDeBruijnGraph m 2 k).ne_of_adj huv
      have hne_coord : ¬ (gapTwoFst u = gapTwoFst v ∧ gapTwoSnd u = gapTwoSnd v) :=
        fun ⟨h0, h1⟩ ↦ hne (gapTwo_ext h0 h1)
      rcases lt_trichotomy (gapTwoFst u) (gapTwoFst v) with hlt | heq | hgt
      · exact .inl ⟨huv, .inl hlt⟩
      · rcases lt_trichotomy (gapTwoSnd u) (gapTwoSnd v) with hs1 | hs2 | hs3
        · exact .inl ⟨huv, .inr ⟨heq, hs1⟩⟩
        · exact absurd ⟨heq, hs2⟩ hne_coord
        · exact .inr ⟨huv.symm, .inr ⟨heq.symm, hs3⟩⟩
      · exact .inr ⟨huv.symm, .inl hgt⟩
  have hno3 : ∀ x y z w : GapWordVertex m 2 k,
      D.Adj x y → D.Adj y z → D.Adj z w → False := by
    intro x y z w hxy hyz hzw
    have h1 : gapTwoFst x + m ≤ gapTwoFst y := gapTwo_fst_add_le_of_lex hk hxy.1 hxy.2
    have h2 : gapTwoFst y + m ≤ gapTwoFst z := gapTwo_fst_add_le_of_lex hk hyz.1 hyz.2
    have h3 : gapTwoFst z + m ≤ gapTwoFst w := gapTwo_fst_add_le_of_lex hk hzw.1 hzw.2
    have hw_lt : gapTwoFst w < k := (w.1.val[0]'(by simp)).isLt
    omega
  rw [SimpleGraph.isWordRepresentable_iff_semiTransitivelyOrientable]
  exact ⟨_, SimpleGraph.Hom.id.isSemiTransitive_pullback_of_no_length_three_path hD hno3⟩

end LengthTwoWordRepresentable

/-! ### 2. Triangle-Freeness of `S^<_m(n, k)` and `S^>_m(n, k)` -/

section TriangleFree

private lemma inc_getElem_one_eq_zero_of_deBruijnAdj {m n k : ℕ} (hn : 2 ≤ n)
    {u v : incGapWordSet m n k} (h : DeBruijnAdj u.1.1 v.1.1) :
    u.1.1.val[1]'(by simp; omega) = v.1.1.val[0]'(by simp; omega) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)] at h
  have h0 := congrArg (fun l : List (Fin k) ↦ l[0]?) h
  have hu1 : (u.1.1.val.drop 1)[0]? = some (u.1.1.val[1]'(by simp; omega)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
  have hv0 : (v.1.1.val.take (n - 1))[0]? = some (v.1.1.val[0]'(by simp; omega)) := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp; omega)]
  rw [hu1, hv0, Option.some.injEq] at h0
  exact h0

private lemma inc_zero_add_m_le_of_deBruijnAdj {m n k : ℕ} (hn : 2 ≤ n)
    {u v : incGapWordSet m n k} (h : DeBruijnAdj u.1.1 v.1.1) :
    (u.1.1.val[0]'(by simp; omega)).val + m ≤ (v.1.1.val[0]'(by simp; omega)).val := by
  have hEq := inc_getElem_one_eq_zero_of_deBruijnAdj hn h
  have hgap := (isIncGapWord_iff.mp u.2) 0 (by simp; omega)
  simpa [hEq] using hgap

private lemma inc_zero_ne_of_adj {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {u v : incGapWordSet m n k} (h : (incSimplifiedDeBruijnGraph m n k).Adj u v) :
    (u.1.1.val[0]'(by simp; omega)).val ≠ (v.1.1.val[0]'(by simp; omega)).val := by
  rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h
  rcases h.2 with huv | hvu
  · have := inc_zero_add_m_le_of_deBruijnAdj hn huv
    omega
  · have := inc_zero_add_m_le_of_deBruijnAdj hn hvu
    omega

private lemma inc_deBruijnAdj_of_adj_of_zero_lt {m n k : ℕ} (hn : 2 ≤ n)
    {u v : incGapWordSet m n k} (h : (incSimplifiedDeBruijnGraph m n k).Adj u v)
    (hlt : (u.1.1.val[0]'(by simp; omega)).val < (v.1.1.val[0]'(by simp; omega)).val) :
    DeBruijnAdj u.1.1 v.1.1 := by
  rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at h
  rcases h.2 with huv | hvu
  · exact huv
  · have := inc_zero_add_m_le_of_deBruijnAdj hn hvu
    omega

private lemma no_inc_triangle_ordered {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {x y z : incGapWordSet m n k}
    (hxy : (incSimplifiedDeBruijnGraph m n k).Adj x y)
    (hxz : (incSimplifiedDeBruijnGraph m n k).Adj x z)
    (hyz : (incSimplifiedDeBruijnGraph m n k).Adj y z)
    (hx_y : (x.1.1.val[0]'(by simp; omega)).val < (y.1.1.val[0]'(by simp; omega)).val)
    (hx_z : (x.1.1.val[0]'(by simp; omega)).val < (z.1.1.val[0]'(by simp; omega)).val) :
    False := by
  have hy_eq : x.1.1.val[1]'(by simp; omega) = y.1.1.val[0]'(by simp; omega) :=
    inc_getElem_one_eq_zero_of_deBruijnAdj hn (inc_deBruijnAdj_of_adj_of_zero_lt hn hxy hx_y)
  have hz_eq : x.1.1.val[1]'(by simp; omega) = z.1.1.val[0]'(by simp; omega) :=
    inc_getElem_one_eq_zero_of_deBruijnAdj hn (inc_deBruijnAdj_of_adj_of_zero_lt hn hxz hx_z)
  exact inc_zero_ne_of_adj hm hn hyz (congrArg Fin.val (hy_eq.symm.trans hz_eq))

/-- For `1 ≤ m` and `2 ≤ n`, the increasing gap-word graph $S^<_m(n, k)$ is triangle-free. -/
theorem incSimplifiedDeBruijnGraph_cliqueFree_three {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (incSimplifiedDeBruijnGraph m n k).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hne_ab := inc_zero_ne_of_adj hm hn hab
  have hne_ac := inc_zero_ne_of_adj hm hn hac
  have hne_bc := inc_zero_ne_of_adj hm hn hbc
  rcases lt_or_gt_of_ne hne_ab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne_ac with h2 | h2
  · exact no_inc_triangle_ordered hm hn hab hac hbc h1 h2
  · exact no_inc_triangle_ordered hm hn hac.symm hbc.symm hab h2 (by omega)
  · exact no_inc_triangle_ordered hm hn hab.symm hbc hac h1 (by omega)
  · rcases lt_or_gt_of_ne hne_bc with h3 | h3
    · exact no_inc_triangle_ordered hm hn hab.symm hbc hac h1 h3
    · exact no_inc_triangle_ordered hm hn hac.symm hbc.symm hab h2 h3

/-- For `1 ≤ m` and `2 ≤ n`, the decreasing gap-word graph $S^>_m(n, k)$ is triangle-free. -/
theorem decSimplifiedDeBruijnGraph_cliqueFree_three {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (decSimplifiedDeBruijnGraph m n k).CliqueFree 3 :=
  (incSimplifiedDeBruijnGraph_cliqueFree_three hm hn).comap
    ⟨(incDecIso m n k).symm.toCopy⟩

end TriangleFree

/-! ### 3. Word Clusters and Cluster Graphs -/

section Clusters

/-- The cluster of a subset `A ⊆ GapWordVertex m n k` with respect to
`ω : GapWordVertex m (n - 1) k` is the subset of words in `A` beginning with `ω` (`take (n - 1)`)
or ending with `ω` (`drop 1`). -/
def wordCluster {m n k : ℕ} (A : Set (GapWordVertex m n k))
    (ω : GapWordVertex m (n - 1) k) : Set (GapWordVertex m n k) :=
  { u ∈ A | u.1.val.take (n - 1) = ω.1.val ∨ u.1.val.drop 1 = ω.1.val }

/-- Definitional unfolding of `wordCluster`. -/
lemma wordCluster_def {m n k : ℕ} (A : Set (GapWordVertex m n k))
    (ω : GapWordVertex m (n - 1) k) :
    wordCluster A ω =
      { u ∈ A | u.1.val.take (n - 1) = ω.1.val ∨ u.1.val.drop 1 = ω.1.val } := rfl

/-- Membership characterization for `wordCluster`. -/
@[simp, grind =]
lemma mem_wordCluster {m n k : ℕ} {A : Set (GapWordVertex m n k)}
    {ω : GapWordVertex m (n - 1) k} {u : GapWordVertex m n k} :
    u ∈ wordCluster A ω ↔
      u ∈ A ∧ (u.1.val.take (n - 1) = ω.1.val ∨ u.1.val.drop 1 = ω.1.val) := Iff.rfl

/-- A cluster `wordCluster A ω` is non-trivial if it contains at least two words. -/
def IsNonTrivialCluster {m n k : ℕ} (A : Set (GapWordVertex m n k))
    (ω : GapWordVertex m (n - 1) k) : Prop :=
  2 ≤ (wordCluster A ω).ncard

/-- Definitional unfolding of `IsNonTrivialCluster`. -/
lemma isNonTrivialCluster_def {m n k : ℕ} (A : Set (GapWordVertex m n k))
    (ω : GapWordVertex m (n - 1) k) :
    IsNonTrivialCluster A ω = (2 ≤ (wordCluster A ω).ncard) := rfl

/-- Characterization of `IsNonTrivialCluster`. -/
@[simp, grind =]
lemma isNonTrivialCluster_iff {m n k : ℕ} {A : Set (GapWordVertex m n k)}
    {ω : GapWordVertex m (n - 1) k} :
    IsNonTrivialCluster A ω ↔ 2 ≤ (wordCluster A ω).ncard := Iff.rfl

/-- The cluster graph $\mathcal{C}(A)$ whose vertices are the non-trivial clusters of `A` and
where two distinct clusters are adjacent when their intersection in `A` is nonempty. -/
def clusterGraph {m n k : ℕ} (A : Set (GapWordVertex m n k)) :
    SimpleGraph { ω : GapWordVertex m (n - 1) k // IsNonTrivialCluster A ω } where
  Adj ω₁ ω₂ := ω₁ ≠ ω₂ ∧ (wordCluster A ω₁.1 ∩ wordCluster A ω₂.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `clusterGraph`. -/
lemma clusterGraph_def {m n k : ℕ} (A : Set (GapWordVertex m n k)) :
    clusterGraph A =
      ({ Adj := fun ω₁ ω₂ ↦ ω₁ ≠ ω₂ ∧ (wordCluster A ω₁.1 ∩ wordCluster A ω₂.1).Nonempty
         symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
         loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :
        SimpleGraph { ω : GapWordVertex m (n - 1) k // IsNonTrivialCluster A ω }) := rfl

/-- Adjacency characterization of `clusterGraph`. -/
@[simp, grind =]
lemma clusterGraph_adj {m n k : ℕ} {A : Set (GapWordVertex m n k)}
    {ω₁ ω₂ : { ω : GapWordVertex m (n - 1) k // IsNonTrivialCluster A ω }} :
    (clusterGraph A).Adj ω₁ ω₂ ↔
      ω₁ ≠ ω₂ ∧ (wordCluster A ω₁.1 ∩ wordCluster A ω₂.1).Nonempty := Iff.rfl

private lemma deBruijnAdj_take_drop {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (u : DeBruijnVertex α n) :
    DeBruijnAdj
      (DeBruijnVertex.mk (u.val.take (n - 1))
        (List.length_take_of_le (by rw [u.length_val]; omega)))
      (DeBruijnVertex.mk (u.val.drop 1) (by simp)) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)]
  exact List.drop_take

/-- When `2 ≤ n`, forgetting the non-triviality subtype embeds the cluster graph $\mathcal{C}(A)$ as
a subgraph of $S_m(n - 1, k)$ via an injective graph homomorphism. -/
def clusterGraphHom {m n k : ℕ} (hn : 2 ≤ n) (A : Set (GapWordVertex m n k)) :
    clusterGraph A →g subSimplifiedDeBruijnGraph m (n - 1) k where
  toFun ω := ω.1
  map_rel' {ω₁ ω₂} h := by
    rw [clusterGraph_adj] at h
    rw [subSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj]
    have hne : ω₁.1.1 ≠ ω₂.1.1 := fun heq ↦ h.1 (Subtype.ext (Subtype.ext heq))
    refine ⟨hne, ?_⟩
    obtain ⟨u, hu₁, hu₂⟩ := h.2
    rw [mem_wordCluster] at hu₁ hu₂
    have hadj := deBruijnAdj_take_drop hn u.1
    let p : DeBruijnVertex (Fin k) (n - 1) :=
      DeBruijnVertex.mk (u.1.val.take (n - 1))
        (List.length_take_of_le (by rw [u.1.length_val]; omega))
    let q : DeBruijnVertex (Fin k) (n - 1) :=
      DeBruijnVertex.mk (u.1.val.drop 1) (by simp)
    rcases hu₁.2 with h1 | h1 <;> rcases hu₂.2 with h2 | h2
    · exact absurd (DeBruijnVertex.ext (h1.symm.trans h2)) hne
    · left
      have hp : ω₁.1.1 = p := DeBruijnVertex.ext h1.symm
      have hq : ω₂.1.1 = q := DeBruijnVertex.ext h2.symm
      rw [hp, hq]
      exact hadj
    · right
      have hp : ω₂.1.1 = p := DeBruijnVertex.ext h2.symm
      have hq : ω₁.1.1 = q := DeBruijnVertex.ext h1.symm
      rw [hp, hq]
      exact hadj
    · exact absurd (DeBruijnVertex.ext (h1.symm.trans h2)) hne

/-- `clusterGraphHom` is injective on vertices. -/
theorem clusterGraphHom_injective {m n k : ℕ} (hn : 2 ≤ n) (A : Set (GapWordVertex m n k)) :
    Function.Injective (clusterGraphHom hn A) :=
  fun _ _ h ↦ Subtype.ext h

section ClusterExample

private def ex0123 : GapWordVertex 1 4 6 := ⟨DeBruijnVertex.mk [0, 1, 2, 3] rfl, by decide⟩
private def ex1234 : GapWordVertex 1 4 6 := ⟨DeBruijnVertex.mk [1, 2, 3, 4] rfl, by decide⟩
private def ex2123 : GapWordVertex 1 4 6 := ⟨DeBruijnVertex.mk [2, 1, 2, 3] rfl, by decide⟩
private def ex2345 : GapWordVertex 1 4 6 := ⟨DeBruijnVertex.mk [2, 3, 4, 5] rfl, by decide⟩

private def exA : Set (GapWordVertex 1 4 6) := {ex0123, ex1234, ex2123, ex2345}

private def exw123 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [1, 2, 3] rfl, by decide⟩
private def exw234 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [2, 3, 4] rfl, by decide⟩
private def exw012 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [0, 1, 2] rfl, by decide⟩
private def exw124 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [1, 2, 4] rfl, by decide⟩

private lemma ex_wordCluster_123 : wordCluster exA exw123 = {ex0123, ex1234, ex2123} := by
  ext u
  simp only [mem_wordCluster, exA, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exfalso
      revert h
      decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl rfl, .inr rfl⟩
    · exact ⟨.inr (.inl rfl), .inl rfl⟩
    · exact ⟨.inr (.inr (.inl rfl)), .inr rfl⟩

private lemma ex_wordCluster_234 : wordCluster exA exw234 = {ex1234, ex2345} := by
  ext u
  simp only [mem_wordCluster, exA, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · exfalso; revert h; decide
    · exact .inl rfl
    · exfalso; revert h; decide
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.inr (.inl rfl), .inr rfl⟩
    · exact ⟨.inr (.inr (.inr rfl)), .inl rfl⟩

private lemma ex_wordCluster_012 : wordCluster exA exw012 = {ex0123} := by
  ext u
  simp only [mem_wordCluster, exA, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · rfl
    · exfalso; revert h; decide
    · exfalso; revert h; decide
    · exfalso; revert h; decide
  · rintro rfl
    exact ⟨.inl rfl, .inl rfl⟩

private lemma ex_wordCluster_124 : wordCluster exA exw124 = ∅ := by
  ext u
  simp only [mem_wordCluster, exA, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Explicit cluster-graph evaluation on `A = {0123, 1234, 2123, 2345}` in `GapWordVertex 1 4 6`:
`123` and `234` form adjacent non-trivial clusters of cardinalities `3` and `2`, `012` forms a
singleton cluster, `124` has an empty cluster, and `123` and `234` are the sole non-trivial
clusters of `A`. -/
theorem clusterGraph_example_witness :
    let A : Set (GapWordVertex 1 4 6) :=
      { ⟨DeBruijnVertex.mk [0, 1, 2, 3] rfl, by decide⟩,
        ⟨DeBruijnVertex.mk [1, 2, 3, 4] rfl, by decide⟩,
        ⟨DeBruijnVertex.mk [2, 1, 2, 3] rfl, by decide⟩,
        ⟨DeBruijnVertex.mk [2, 3, 4, 5] rfl, by decide⟩ }
    let w123 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [1, 2, 3] rfl, by decide⟩
    let w234 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [2, 3, 4] rfl, by decide⟩
    let w012 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [0, 1, 2] rfl, by decide⟩
    let w124 : GapWordVertex 1 3 6 := ⟨DeBruijnVertex.mk [1, 2, 4] rfl, by decide⟩
    (wordCluster A w123).ncard = 3 ∧
      (wordCluster A w012).ncard = 1 ∧
      (wordCluster A w124).ncard = 0 ∧
      (∃ (h1 : IsNonTrivialCluster A w123) (h2 : IsNonTrivialCluster A w234),
        (clusterGraph A).Adj ⟨w123, h1⟩ ⟨w234, h2⟩) ∧
      (∀ ω : GapWordVertex 1 3 6, IsNonTrivialCluster A ω ↔ ω = w123 ∨ ω = w234) := by
  change (wordCluster exA exw123).ncard = 3 ∧
    (wordCluster exA exw012).ncard = 1 ∧
    (wordCluster exA exw124).ncard = 0 ∧
    (∃ (h1 : IsNonTrivialCluster exA exw123) (h2 : IsNonTrivialCluster exA exw234),
      (clusterGraph exA).Adj ⟨exw123, h1⟩ ⟨exw234, h2⟩) ∧
    (∀ ω : GapWordVertex 1 3 6, IsNonTrivialCluster exA ω ↔ ω = exw123 ∨ ω = exw234)
  have hne0123_1234 : ex0123 ≠ ex1234 := by decide
  have hne0123_2123 : ex0123 ≠ ex2123 := by decide
  have hne1234_2123 : ex1234 ≠ ex2123 := by decide
  have hne1234_2345 : ex1234 ≠ ex2345 := by decide
  have hcard123 : (wordCluster exA exw123).ncard = 3 := by
    rw [ex_wordCluster_123, Set.ncard_insert_of_notMem (by simp [hne0123_1234, hne0123_2123]),
      Set.ncard_insert_of_notMem (by simp [hne1234_2123]), Set.ncard_singleton]
  have hcard234 : (wordCluster exA exw234).ncard = 2 := by
    rw [ex_wordCluster_234, Set.ncard_insert_of_notMem (by simp [hne1234_2345]),
      Set.ncard_singleton]
  have hcard012 : (wordCluster exA exw012).ncard = 1 := by
    rw [ex_wordCluster_012, Set.ncard_singleton]
  have hcard124 : (wordCluster exA exw124).ncard = 0 := by
    rw [ex_wordCluster_124, Set.ncard_empty]
  have hnt123 : IsNonTrivialCluster exA exw123 := by rw [isNonTrivialCluster_iff, hcard123]; omega
  have hnt234 : IsNonTrivialCluster exA exw234 := by rw [isNonTrivialCluster_iff, hcard234]
  refine ⟨hcard123, hcard012, hcard124, ⟨hnt123, hnt234, ?_⟩, fun ω ↦ ?_⟩
  · rw [clusterGraph_adj]
    have hne123_234 : exw123 ≠ exw234 := by decide
    refine ⟨fun h ↦ hne123_234 (congrArg Subtype.val h), ⟨ex1234, ?_, ?_⟩⟩
    · rw [ex_wordCluster_123]; simp
    · rw [ex_wordCluster_234]; simp
  · constructor
    · intro hnt
      rw [isNonTrivialCluster_iff] at hnt
      have hsub : wordCluster exA ω ⊆ exA := fun _ hu ↦ (mem_wordCluster.mp hu).1
      have hfin : (wordCluster exA ω).Finite :=
        (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
          (Set.finite_singleton _)))).subset hsub
      have hpos : 0 < (wordCluster exA ω).ncard := by omega
      obtain ⟨u, hu⟩ := (Set.ncard_pos hfin).mp hpos
      have ⟨v, hv, huv⟩ : ∃ v ∈ wordCluster exA ω, u ≠ v := by
        by_contra! huniq
        have hsing : wordCluster exA ω = {u} :=
          Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun z hz ↦ (huniq z hz).symm⟩
        rw [hsing, Set.ncard_singleton] at hnt
        omega
      by_contra hnone
      push Not at hnone
      have hval123 : ω.1.val ≠ [1, 2, 3] :=
        fun h ↦ hnone.1 (Subtype.ext (DeBruijnVertex.ext h))
      have hval234 : ω.1.val ≠ [2, 3, 4] :=
        fun h ↦ hnone.2 (Subtype.ext (DeBruijnVertex.ext h))
      have hu_mem := mem_wordCluster.mp hu
      have hv_mem := mem_wordCluster.mp hv
      simp only [exA, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem hv_mem
      rcases hu_mem.1 with rfl | rfl | rfl | rfl
      · have h012 : ω.1.val = [0, 1, 2] := by
          rcases hu_mem.2 with h | h
          · exact h.symm
          · exact absurd h.symm hval123
        have hv012 : v ∈ wordCluster exA exw012 := by
          rw [mem_wordCluster]
          exact ⟨hv_mem.1, by simpa [h012, exw012] using hv_mem.2⟩
        rw [ex_wordCluster_012, Set.mem_singleton_iff] at hv012
        exact huv hv012.symm
      · rcases hu_mem.2 with h | h
        · exact hval123 h.symm
        · exact hval234 h.symm
      · have h212 : ω.1.val = [2, 1, 2] := by
          rcases hu_mem.2 with h | h
          · exact h.symm
          · exact absurd h.symm hval123
        rcases hv_mem.1 with rfl | rfl | rfl | rfl
        · have hv2 := hv_mem.2; rw [h212] at hv2; revert hv2; decide
        · have hv2 := hv_mem.2; rw [h212] at hv2; revert hv2; decide
        · exact huv rfl
        · have hv2 := hv_mem.2; rw [h212] at hv2; revert hv2; decide
      · have h345 : ω.1.val = [3, 4, 5] := by
          rcases hu_mem.2 with h | h
          · exact absurd h.symm hval234
          · exact h.symm
        rcases hv_mem.1 with rfl | rfl | rfl | rfl
        · have hv2 := hv_mem.2; rw [h345] at hv2; revert hv2; decide
        · have hv2 := hv_mem.2; rw [h345] at hv2; revert hv2; decide
        · have hv2 := hv_mem.2; rw [h345] at hv2; revert hv2; decide
        · exact huv rfl
    · rintro (rfl | rfl)
      exacts [hnt123, hnt234]

end ClusterExample

end Clusters

/-! ### 4. Bipartiteness of $S^<_m(2, 4m)$ and $S^<_m(n, k)$ -/

section BipartiteSubgraphs

private lemma length_ge_two_of_edges_not_mem {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) {p : G.Walk a b} (hno : s(a, b) ∉ p.edges) : 2 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj q =>
    cases q with
    | nil =>
      exfalso
      apply hno
      simp
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma isChordless_of_oddGirth_eq_length {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hodd : Odd c.length) (hmin : G.oddGirth = c.length)
    {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) (hadj : G.Adj u v) :
    s(u, v) ∈ c.edges := by
  classical
  by_contra hnot
  have huv : u ≠ v := hadj.ne
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hlen' : c'.length = c.length := c.length_rotate u hu
  have hv' : v ∈ c'.support := (c.mem_support_rotate_iff u hu).mpr hv
  have hnot' : s(u, v) ∉ c'.edges := fun h ↦ hnot ((c.rotate_edges u hu).perm.mem_iff.mp h)
  let p₁ := c'.takeUntil v hv'
  let p₂ := c'.dropUntil v hv'
  have hspec : p₁.append p₂ = c' := c'.take_spec hv'
  have hsum : p₁.length + p₂.length = c.length := by
    rw [← hlen', ← hspec, SimpleGraph.Walk.length_append]
  have hp₁_path : p₁.IsPath := hc'.isPath_takeUntil hv'
  have hp₁_not_nil : ¬ p₁.Nil := (SimpleGraph.Walk.nil_takeUntil c' hv').not.mpr huv
  have hp₂_path : p₂.IsPath := (hspec.symm ▸ hc').isPath_of_append_right hp₁_not_nil
  have hp₁_sub : p₁.edges ⊆ c'.edges := c'.edges_takeUntil_subset_edges hv'
  have hp₂_sub : p₂.edges ⊆ c'.edges := c'.edges_dropUntil_subset_edges hv'
  have hp₁_len : 2 ≤ p₁.length :=
    length_ge_two_of_edges_not_mem huv fun h ↦ hnot' (hp₁_sub h)
  have hp₂_len : 2 ≤ p₂.length :=
    length_ge_two_of_edges_not_mem huv.symm fun h ↦
      hnot' (hp₂_sub (by simpa [Sym2.eq_swap] using h))
  have heven_or : Even p₁.length ∨ Even p₂.length := by
    by_contra! hnoeven
    have hevenc : Even c.length := hsum ▸ hnoeven.1.add_odd hnoeven.2
    exact (Nat.not_even_iff_odd.mpr hodd) hevenc
  rcases heven_or with hev₁ | hev₂
  · let q₁ : G.Walk v v := .cons hadj.symm p₁
    have hq₁_cyc : q₁.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p₁ hadj.symm).mpr
      ⟨hp₁_path, fun h ↦ hnot' (hp₁_sub (by simpa [Sym2.eq_swap] using h))⟩
    have hq₁_odd : Odd q₁.length := by
      simpa [q₁, SimpleGraph.Walk.length_cons] using hev₁.add_one
    have hle : G.oddGirth ≤ q₁.length := hq₁_cyc.oddGirth_le_length hq₁_odd
    simp only [q₁, SimpleGraph.Walk.length_cons] at hle
    omega
  · let q₂ : G.Walk u u := .cons hadj p₂
    have hq₂_cyc : q₂.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff p₂ hadj).mpr
      ⟨hp₂_path, fun h ↦ hnot' (hp₂_sub h)⟩
    have hq₂_odd : Odd q₂.length := by
      simpa [q₂, SimpleGraph.Walk.length_cons] using hev₂.add_one
    have hle : G.oddGirth ≤ q₂.length := hq₂_cyc.oddGirth_le_length hq₂_odd
    simp only [q₂, SimpleGraph.Walk.length_cons] at hle
    omega

private lemma isBipartite_inc_empty_zero (n : ℕ) (hn : 1 ≤ n) :
    (incSimplifiedDeBruijnGraph 0 n 0).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ Fin.elim0 (u.1.1.val[0]'(by simp; omega))) ?_⟩
  intro u _ _
  exact Fin.elim0 (u.1.1.val[0]'(by simp; omega))

private lemma inc_two_no_three_dir_chain {m : ℕ}
    {a b c d : incGapWordSet m 2 (4 * m)}
    (hab : DeBruijnAdj a.1.1 b.1.1) (hbc : DeBruijnAdj b.1.1 c.1.1)
    (hcd : DeBruijnAdj c.1.1 d.1.1) : False := by
  have h1 := inc_zero_add_m_le_of_deBruijnAdj le_rfl hab
  have h2 := inc_zero_add_m_le_of_deBruijnAdj le_rfl hbc
  have h3 := inc_zero_add_m_le_of_deBruijnAdj le_rfl hcd
  have h4 := (isIncGapWord_iff.mp d.2) 0 (by simp)
  have hlt := (d.1.1.val[1]'(by simp)).isLt
  omega

private lemma inc_two_chord_tft {m k : ℕ}
    {v₀ v₁ v₂ v₃ : incGapWordSet m 2 k}
    (h01 : DeBruijnAdj v₀.1.1 v₁.1.1) (h21 : DeBruijnAdj v₂.1.1 v₁.1.1)
    (h23 : DeBruijnAdj v₂.1.1 v₃.1.1) : DeBruijnAdj v₀.1.1 v₃.1.1 := by
  have e01 := inc_getElem_one_eq_zero_of_deBruijnAdj le_rfl h01
  have e21 := inc_getElem_one_eq_zero_of_deBruijnAdj le_rfl h21
  have e23 := inc_getElem_one_eq_zero_of_deBruijnAdj le_rfl h23
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ 2)]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [List.getElem_drop, List.getElem_take]
    exact e01.trans (e21.symm.trans e23)

private lemma cycle_getVert_adj {V : Type*} {G : SimpleGraph V} {v₀ : V} {c : G.Walk v₀ v₀}
    (hL : 2 ≤ c.length) (i : Fin c.length) :
    G.Adj (c.getVert i.val) (c.getVert (let _ : NeZero c.length := ⟨by omega⟩; (i + 1).val)) := by
  have : NeZero c.length := ⟨by omega⟩
  have h1 : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  have hadj := c.adj_getVert_succ i.isLt
  by_cases hlt : i.val + 1 < c.length
  · have hval : (i + 1).val = i.val + 1 := by
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    rwa [hval]
  · have heq : i.val + 1 = c.length := by have := i.isLt; omega
    have hval : (i + 1).val = 0 := by
      rw [Fin.val_add, h1, heq, Nat.mod_self]
    have h0 : c.getVert c.length = c.getVert 0 := by rw [c.getVert_length, c.getVert_zero]
    have hvert : c.getVert (i.val + 1) = c.getVert (i + 1).val := by rw [heq, h0, hval]
    exact hvert ▸ hadj

private lemma cycle_chordless_adj_iff {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hchord : ∀ ⦃u v : V⦄, u ∈ c.support → v ∈ c.support →
      G.Adj u v → s(u, v) ∈ c.edges) [NeZero c.length] (i j : Fin c.length)
    (hadj : G.Adj (c.getVert i.val) (c.getVert j.val)) : j = i + 1 ∨ i = j + 1 := by
  have hL : 3 ≤ c.length := hc.three_le_length
  have h1 : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  have hinj : ∀ a b : Fin c.length, c.getVert a.val = c.getVert b.val → a = b := fun a b hab ↦
    Fin.ext (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; have := a.isLt; omega)
      (by simp only [Set.mem_ofPred_eq]; have := b.isLt; omega) hab)
  have hedge : s(c.getVert i.val, c.getVert j.val) ∈ c.edges :=
    hchord (c.getVert_mem_support _) (c.getVert_mem_support _) hadj
  obtain ⟨k, hk, hsym⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists c).mp hedge
  let k' : Fin c.length := ⟨k, hk⟩
  have hkv : c.getVert k = c.getVert k'.val := rfl
  have hk1 : c.getVert (k + 1) = c.getVert (k' + 1).val := by
    by_cases hlt : k + 1 < c.length
    · have hval : (k' + 1).val = k + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      simp [k', hval]
    · have heq : k + 1 = c.length := by omega
      have hval : (k' + 1).val = 0 := by
        rw [Fin.val_add, h1]
        change (k + 1) % c.length = 0
        rw [heq, Nat.mod_self]
      rw [heq, c.getVert_length, hval, c.getVert_zero]
  rw [hkv, hk1, Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [← hinj _ _ h1, ← hinj _ _ h2]
  · right; rw [← hinj _ _ h1, ← hinj _ _ h2]

private lemma fin_add_three_ne_self_add_one {L : ℕ} (hL : 5 ≤ L) (i : Fin L) :
    let _ : NeZero L := ⟨by omega⟩
    i + 3 ≠ i ∧ i + 3 ≠ i + 1 ∧ i ≠ i + 3 + 1 := by
  have : NeZero L := ⟨by omega⟩
  have h3 : (3 : Fin L).val = 3 := by simp [Nat.mod_eq_of_lt (by omega : 3 < L)]
  have h1 : (1 : Fin L).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
  have h4 : (4 : Fin L).val = 4 := by simp [Nat.mod_eq_of_lt (by omega : 4 < L)]
  have h31 : (3 : Fin L) + 1 = 4 := by
    apply Fin.ext; rw [Fin.val_add, h3, h1, h4]; exact Nat.mod_eq_of_lt (by omega)
  have hi := i.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg Fin.val h
    rw [Fin.val_add, h3] at hv
    by_cases hlt : i.val + 3 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_add, h3, h1] at hv
    by_cases hlt1 : i.val + 3 < L <;> by_cases hlt2 : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hlt2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have heq : i + 3 + 1 = i + (4 : Fin L) := by rw [add_assoc, h31]
    rw [heq] at h
    have hv := congrArg Fin.val h.symm
    rw [Fin.val_add, h4] at hv
    by_cases hlt : i.val + 4 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- For every `m`, the increasing gap-word graph $S^<_m(2, 4m)$ is bipartite. -/
theorem isBipartite_incSimplifiedDeBruijnGraph_two_four_mul (m : ℕ) :
    (incSimplifiedDeBruijnGraph m 2 (4 * m)).IsBipartite := by
  classical
  by_cases hm : m = 0
  · subst hm
    simpa using isBipartite_inc_empty_zero 2 (by omega)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  by_contra hnb
  obtain ⟨v₀, c, hc, hodd, hmin⟩ := SimpleGraph.exists_oddGirth_eq_length hnb
  have hchord : ∀ ⦃u v⦄, u ∈ c.support → v ∈ c.support →
      (incSimplifiedDeBruijnGraph m 2 (4 * m)).Adj u v → s(u, v) ∈ c.edges :=
    fun _ _ hu hv hadj ↦ isChordless_of_oddGirth_eq_length hc hodd hmin hu hv hadj
  have hcf : (incSimplifiedDeBruijnGraph m 2 (4 * m)).CliqueFree 3 :=
    incSimplifiedDeBruijnGraph_cliqueFree_three hm1 le_rfl
  have h5_eodd : 5 ≤ (incSimplifiedDeBruijnGraph m 2 (4 * m)).eoddGirth :=
    SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  have h5_le : 5 ≤ c.length := by
    rw [← hmin]
    have hcast := SimpleGraph.natCast_oddGirth_eq_eoddGirth hnb
    rw [← hcast] at h5_eodd
    exact ENat.natCast_le_natCast.mp h5_eodd
  have hLpos : 0 < c.length := by omega
  have : NeZero c.length := ⟨hLpos.ne'⟩
  have h1 : (1 : Fin c.length).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  have h2 : (2 : Fin c.length).val = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < c.length)]
  have h3 : (3 : Fin c.length).val = 3 := by simp [Nat.mod_eq_of_lt (by omega : 3 < c.length)]
  have h11 : (1 : Fin c.length) + 1 = 2 := by
    apply Fin.ext; rw [Fin.val_add, h1, h2]; exact Nat.mod_eq_of_lt (by omega)
  have h21 : (2 : Fin c.length) + 1 = 3 := by
    apply Fin.ext; rw [Fin.val_add, h2, h1, h3]; exact Nat.mod_eq_of_lt (by omega)
  have hadd2 : ∀ x : Fin c.length, x + 1 + 1 = x + 2 := fun x ↦ by rw [add_assoc, h11]
  have hadd3 : ∀ x : Fin c.length, x + 2 + 1 = x + 3 := fun x ↦ by rw [add_assoc, h21]
  let v : Fin c.length → incGapWordSet m 2 (4 * m) := fun i ↦ c.getVert i.val
  let fwd : Fin c.length → Bool := fun i ↦ decide (DeBruijnAdj (v i).1.1 (v (i + 1)).1.1)
  have hfwd_true : ∀ i : Fin c.length, fwd i = true → DeBruijnAdj (v i).1.1 (v (i + 1)).1.1 :=
    fun i h ↦ decide_eq_true_eq.mp h
  have hfwd_false : ∀ i : Fin c.length, fwd i = false →
      DeBruijnAdj (v (i + 1)).1.1 (v i).1.1 := by
    intro i h
    have hadj := cycle_getVert_adj (by omega : 2 ≤ c.length) i
    rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
    exact hadj.2.resolve_left (decide_eq_false_iff_not.mp h)
  have hno_ttt : ∀ i : Fin c.length,
      ¬ (fwd i = true ∧ fwd (i + 1) = true ∧ fwd (i + 2) = true) := by
    intro i ⟨h1, h2, h3⟩
    have ha := hfwd_true i h1
    have hb := hfwd_true (i + 1) h2
    have hc' := hfwd_true (i + 2) h3
    rw [hadd2] at hb
    rw [hadd3] at hc'
    exact inc_two_no_three_dir_chain ha hb hc'
  have hno_fff : ∀ i : Fin c.length,
      ¬ (fwd i = false ∧ fwd (i + 1) = false ∧ fwd (i + 2) = false) := by
    intro i ⟨h1, h2, h3⟩
    have ha := hfwd_false i h1
    have hb := hfwd_false (i + 1) h2
    have hc' := hfwd_false (i + 2) h3
    rw [hadd2] at hb
    rw [hadd3] at hc'
    exact inc_two_no_three_dir_chain hc' hb ha
  have hno_tft : ∀ i : Fin c.length,
      ¬ (fwd i = true ∧ fwd (i + 1) = false ∧ fwd (i + 2) = true) := by
    intro i ⟨h1, h2, h3⟩
    have ha := hfwd_true i h1
    have hb := hfwd_false (i + 1) h2
    have hc' := hfwd_true (i + 2) h3
    rw [hadd2] at hb
    rw [hadd3] at hc'
    have h03 := inc_two_chord_tft ha hb hc'
    have ⟨hne0, hne1, hne2⟩ := fin_add_three_ne_self_add_one h5_le i
    have hv_ne : v i ≠ v (i + 3) := fun heq ↦
      hne0.symm (Fin.ext (hc.getVert_injOn' (by simp; have := i.isLt; omega)
        (by simp; have := (i + 3).isLt; omega) heq))
    have hadj03 : (incSimplifiedDeBruijnGraph m 2 (4 * m)).Adj (v i) (v (i + 3)) := by
      rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj]
      exact ⟨fun heq ↦ hv_ne (Subtype.ext (Subtype.ext heq)), .inl h03⟩
    rcases cycle_chordless_adj_iff hc hchord i (i + 3) hadj03 with heq | heq
    · exact hne1 heq
    · exact hne2 heq
  have hno_ftf : ∀ i : Fin c.length,
      ¬ (fwd i = false ∧ fwd (i + 1) = true ∧ fwd (i + 2) = false) := by
    intro i ⟨h1, h2, h3⟩
    have ha := hfwd_false i h1
    have hb := hfwd_true (i + 1) h2
    have hc' := hfwd_false (i + 2) h3
    rw [hadd2] at hb
    rw [hadd3] at hc'
    have h30 := inc_two_chord_tft hc' hb ha
    have ⟨hne0, hne1, hne2⟩ := fin_add_three_ne_self_add_one h5_le i
    have hv_ne : v (i + 3) ≠ v i := fun heq ↦
      hne0 (Fin.ext (hc.getVert_injOn' (by simp; have := (i + 3).isLt; omega)
        (by simp; have := i.isLt; omega) heq))
    have hadj30 : (incSimplifiedDeBruijnGraph m 2 (4 * m)).Adj (v (i + 3)) (v i) := by
      rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj]
      exact ⟨fun heq ↦ hv_ne (Subtype.ext (Subtype.ext heq)), .inl h30⟩
    rcases cycle_chordless_adj_iff hc hchord (i + 3) i hadj30 with heq | heq
    · exact hne2 heq
    · exact hne1 heq
  have hstep : ∀ i : Fin c.length, fwd (i + 2) = !(fwd i) := by
    intro i
    cases hi : fwd i <;> cases hi1 : fwd (i + 1) <;> cases hi2 : fwd (i + 2)
    · exact absurd ⟨hi, hi1, hi2⟩ (hno_fff i)
    · rfl
    · exact absurd ⟨hi, hi1, hi2⟩ (hno_ftf i)
    · rfl
    · rfl
    · exact absurd ⟨hi, hi1, hi2⟩ (hno_tft i)
    · rfl
    · exact absurd ⟨hi, hi1, hi2⟩ (hno_ttt i)
  let idx : ℕ → Fin c.length := fun t ↦ ⟨t % c.length, Nat.mod_lt t hLpos⟩
  have hidx0 : idx 0 = 0 := Fin.ext (by simp [idx])
  have hidx2 : ∀ t : ℕ, idx (2 * (t + 1)) = idx (2 * t) + 2 := fun t ↦ by
    apply Fin.ext
    simp [idx, Fin.val_add, Nat.mul_add, Nat.add_mod]
  have hiter : ∀ t : ℕ, fwd (idx (2 * t)) = if Even t then fwd 0 else !(fwd 0) := by
    intro t
    induction t with
    | zero => simp [hidx0]
    | succ t ih =>
      rw [hidx2, hstep, ih]
      have hev : Even (t + 1) ↔ ¬ Even t := Nat.even_add_one
      by_cases ht : Even t <;> simp [ht, hev]
  have hL : fwd (idx (2 * c.length)) = fwd 0 := by
    have hmod : idx (2 * c.length) = 0 := by
      apply Fin.ext
      simp [idx]
    rw [hmod]
  rw [hiter c.length] at hL
  split_ifs at hL with hev
  · exact (Nat.not_even_iff_odd.mpr hodd) hev
  · cases h0 : fwd 0 <;> simp [h0] at hL

/-- For any `k ≤ 4 * m`, $S^<_m(2, k)$ is bipartite. -/
theorem isBipartite_incSimplifiedDeBruijnGraph_two {m k : ℕ} (hk : k ≤ 4 * m) :
    (incSimplifiedDeBruijnGraph m 2 k).IsBipartite :=
  (isBipartite_incSimplifiedDeBruijnGraph_two_four_mul m).of_hom
    (incSimplifiedDeBruijnGraphEmbLe m 2 hk).toHom

private def shiftIncWord {m n : ℕ} (a b : incGapWordSet m (n + 1) (2 * m * (n + 1)))
    (hab : DeBruijnAdj a.1.1 b.1.1) : incGapWordSet m n (2 * m * n) :=
  let w : List (Fin (2 * m * n)) := List.ofFn fun r : Fin n ↦
    ⟨(a.1.1.val[1 + r.1]'(by simp; omega)).val - m, by
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      have ha_drop : a.1.1.val.drop 1 = b.1.1.val.take n := by
        rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n + 1)] at hab
        simpa using hab
      have hdrop_get := congrArg (fun l : List (Fin (2 * m * (n + 1))) ↦ l[r.1]?) ha_drop
      have hal : (a.1.1.val.drop 1)[r.1]? = some (a.1.1.val[1 + r.1]'(by simp; omega)) := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
      have hbl : (b.1.1.val.take n)[r.1]? = some (b.1.1.val[r.1]'(by simp)) := by
        rw [List.getElem?_take_of_lt r.isLt, List.getElem?_eq_getElem (by simp)]
      rw [hal, hbl, Option.some.injEq] at hdrop_get
      have ha_0 := (isIncGapWord_iff.mp a.2) 0 (by simp; omega)
      simp only [Nat.zero_add] at ha_0
      have ha_r := a.2.getElem_add_mul_le (by omega : 1 ≤ 1 + r.1) (by simp; omega)
      have hb_r := b.2.getElem_add_mul_le (by omega : r.1 ≤ n) (by simp)
      have hb_lt := (b.1.1.val[n]'(by simp)).isLt
      have hval_eq : (a.1.1.val[1 + r.1]'(by simp; omega)).val =
          (b.1.1.val[r.1]'(by simp)).val := congrArg Fin.val hdrop_get
      have hm1 : 1 ≤ n - r.1 := by omega
      have hmul : 1 * m ≤ (n - r.1) * m := Nat.mul_le_mul_right m hm1
      rw [Nat.one_mul] at hmul
      have harith : 2 * m * (n + 1) = 2 * m * n + 2 * m := by ring
      omega⟩
  have hinc : IsIncGapWord m w := by
    rw [isIncGapWord_iff]
    intro i hi
    simp only [w, List.length_ofFn] at hi
    simp only [w, List.getElem_ofFn]
    have ha_step := (isIncGapWord_iff.mp a.2) (1 + i) (by simp; omega)
    have ha_0 := (isIncGapWord_iff.mp a.2) 0 (by simp; omega)
    simp only [Nat.zero_add] at ha_0
    have ha_i := a.2.getElem_add_mul_le (by omega : 1 ≤ 1 + i) (by simp; omega)
    have heq1 : 1 + i + 1 = 1 + (i + 1) := by omega
    simp only [heq1] at ha_step
    omega
  ⟨⟨DeBruijnVertex.mk w (by simp [w]), mem_gapWordSet.mpr (isGapWord_of_isIncGapWord hinc)⟩,
    mem_incGapWordSet.mpr hinc⟩

private lemma shiftIncWord_getElem {m n : ℕ} (a b : incGapWordSet m (n + 1) (2 * m * (n + 1)))
    (hab : DeBruijnAdj a.1.1 b.1.1) (i : ℕ) (hi : i < n) :
    ((shiftIncWord a b hab).1.1.val[i]'(by simp only [DeBruijnVertex.length_val]; exact hi)).val =
      (a.1.1.val[1 + i]'(by simp; omega)).val - m := by
  simp [shiftIncWord]

private lemma shiftIncWord_eq_of_eq_left {m n : ℕ}
    {a b₁ b₂ : incGapWordSet m (n + 1) (2 * m * (n + 1))}
    (h1 : DeBruijnAdj a.1.1 b₁.1.1) (h2 : DeBruijnAdj a.1.1 b₂.1.1) :
    shiftIncWord a b₁ h1 = shiftIncWord a b₂ h2 := by
  ext1; ext1; ext1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hin : i < n := by simpa using hi
  apply Fin.ext
  rw [shiftIncWord_getElem a b₁ h1 i hin, shiftIncWord_getElem a b₂ h2 i hin]

private lemma shiftIncWord_eq_of_eq_right {m n : ℕ}
    {a₁ a₂ b : incGapWordSet m (n + 1) (2 * m * (n + 1))}
    (h1 : DeBruijnAdj a₁.1.1 b.1.1) (h2 : DeBruijnAdj a₂.1.1 b.1.1) :
    shiftIncWord a₁ b h1 = shiftIncWord a₂ b h2 := by
  have hd1 : a₁.1.1.val.drop 1 = b.1.1.val.take n := by
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n + 1)] at h1
    simpa using h1
  have hd2 : a₂.1.1.val.drop 1 = b.1.1.val.take n := by
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n + 1)] at h2
    simpa using h2
  ext1; ext1; ext1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hin : i < n := by simpa using hi
  apply Fin.ext
  rw [shiftIncWord_getElem a₁ b h1 i hin, shiftIncWord_getElem a₂ b h2 i hin]
  have h1' := congrArg (fun l : List (Fin (2 * m * (n + 1))) ↦ l[i]?) hd1
  have h2' := congrArg (fun l : List (Fin (2 * m * (n + 1))) ↦ l[i]?) hd2
  have hg1 : (a₁.1.1.val.drop 1)[i]? = some (a₁.1.1.val[1 + i]'(by simp; omega)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
  have hg2 : (a₂.1.1.val.drop 1)[i]? = some (a₂.1.1.val[1 + i]'(by simp; omega)) := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
  have hEq : a₁.1.1.val[1 + i]'(by simp; omega) = a₂.1.1.val[1 + i]'(by simp; omega) := by
    rw [← Option.some.injEq, ← hg1, ← hg2, h1', h2']
  rw [hEq]

private lemma adj_shiftIncWord_of_chain {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {a b c : incGapWordSet m (n + 1) (2 * m * (n + 1))}
    (hab : DeBruijnAdj a.1.1 b.1.1) (hbc : DeBruijnAdj b.1.1 c.1.1) :
    (incSimplifiedDeBruijnGraph m n (2 * m * n)).Adj
      (shiftIncWord a b hab) (shiftIncWord b c hbc) := by
  have hd1 : a.1.1.val.drop 1 = b.1.1.val.take n := by
    rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n + 1)] at hab
    simpa using hab
  have hget_b : ∀ i, (hi : i < n) →
      (a.1.1.val[1 + i]'(by simp; omega)).val = (b.1.1.val[i]'(by simp; omega)).val := by
    intro i hi
    have h1 := congrArg (fun l : List (Fin (2 * m * (n + 1))) ↦ l[i]?) hd1
    have hg1 : (a.1.1.val.drop 1)[i]? = some (a.1.1.val[1 + i]'(by simp; omega)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
    have hg2 : (b.1.1.val.take n)[i]? = some (b.1.1.val[i]'(by simp; omega)) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by simp; omega)]
    rw [hg1, hg2, Option.some.injEq] at h1
    exact congrArg Fin.val h1
  have hne : (shiftIncWord a b hab).1.1 ≠ (shiftIncWord b c hbc).1.1 := by
    intro heq
    have h0 := congrArg (fun u : DeBruijnVertex (Fin (2 * m * n)) n ↦
      (u.val[0]'(by simp; omega)).val) heq
    rw [shiftIncWord_getElem a b hab 0 (by omega), shiftIncWord_getElem b c hbc 0 (by omega),
      hget_b 0 (by omega)] at h0
    simp only [Nat.add_zero] at h0
    have ha0 := (isIncGapWord_iff.mp a.2) 0 (by simp; omega)
    have hb0 := (isIncGapWord_iff.mp b.2) 0 (by simp; omega)
    simp only [Nat.zero_add] at ha0 hb0
    have hba := hget_b 0 (by omega)
    simp only [Nat.add_zero] at hba
    omega
  rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj]
  refine ⟨hne, .inl ?_⟩
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n)]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < n - 1 := by
    simp only [List.length_drop, DeBruijnVertex.length_val] at hi
    exact hi
  rw [List.getElem_drop, List.getElem_take]
  apply Fin.ext
  rw [shiftIncWord_getElem a b hab (1 + i) (by omega), shiftIncWord_getElem b c hbc i (by omega),
    hget_b (1 + i) (by omega)]

private lemma isBipartite_inc_succ_of_isBipartite {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (ih : (incSimplifiedDeBruijnGraph m n (2 * m * n)).IsBipartite) :
    (incSimplifiedDeBruijnGraph m (n + 1) (2 * m * (n + 1))).IsBipartite := by
  classical
  let G := incSimplifiedDeBruijnGraph m (n + 1) (2 * m * (n + 1))
  let H := incSimplifiedDeBruijnGraph m n (2 * m * n)
  rw [SimpleGraph.isBipartite_iff_forall_walk_even]
  intro v₀ w
  by_contra hnot_even
  have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot_even
  have hLpos : 0 < w.length := Odd.pos hodd
  have hLgt1 : 1 < w.length := by
    by_contra hle1
    have hlen1 : w.length = 1 := by omega
    have hadj := w.adj_getVert_succ (by omega : 0 < w.length)
    rw [show (0 + 1 : ℕ) = w.length by omega, w.getVert_zero, w.getVert_length] at hadj
    exact G.ne_of_adj hadj rfl
  have : NeZero w.length := ⟨hLpos.ne'⟩
  have h1 : (1 : Fin w.length).val = 1 := by simp [Nat.mod_eq_of_lt hLgt1]
  let v : Fin w.length → incGapWordSet m (n + 1) (2 * m * (n + 1)) := fun i ↦ w.getVert i.val
  have hv_adj : ∀ i : Fin w.length, G.Adj (v i) (v (i + 1)) := fun i ↦ by
    have hadj := w.adj_getVert_succ i.isLt
    by_cases hlt : i.val + 1 < w.length
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      change G.Adj (w.getVert i.val) (w.getVert (i + 1).val)
      rwa [hval]
    · have heq : i.val + 1 = w.length := by have := i.isLt; omega
      have hval : (i + 1).val = 0 := by
        rw [Fin.val_add, h1, heq, Nat.mod_self]
      have h0 : w.getVert w.length = w.getVert 0 := by rw [w.getVert_length, w.getVert_zero]
      have hvert : w.getVert (i.val + 1) = w.getVert (i + 1).val := by rw [heq, h0, hval]
      change G.Adj (w.getVert i.val) (w.getVert (i + 1).val)
      exact hvert ▸ hadj
  let fwd : Fin w.length → Bool := fun i ↦ decide (DeBruijnAdj (v i).1.1 (v (i + 1)).1.1)
  have hfwd_true : ∀ i : Fin w.length, fwd i = true → DeBruijnAdj (v i).1.1 (v (i + 1)).1.1 :=
    fun i h ↦ decide_eq_true_eq.mp h
  have hfwd_false : ∀ i : Fin w.length, fwd i = false →
      DeBruijnAdj (v (i + 1)).1.1 (v i).1.1 := by
    intro i h
    have hadj := hv_adj i
    rw [incSimplifiedDeBruijnGraph_adj, simplifiedDeBruijnGraph_adj] at hadj
    exact hadj.2.resolve_left (decide_eq_false_iff_not.mp h)
  let ov : Fin w.length → incGapWordSet m n (2 * m * n) := fun i ↦
    if h : fwd i = true then shiftIncWord (v i) (v (i + 1)) (hfwd_true i h)
    else shiftIncWord (v (i + 1)) (v i) (hfwd_false i (Bool.eq_false_iff.mpr h))
  have hstep_walk : ∀ i : Fin w.length,
      (fwd i = fwd (i + 1) → H.Adj (ov i) (ov (i + 1))) ∧
      (fwd i ≠ fwd (i + 1) → ov i = ov (i + 1)) := by
    intro i
    cases hi : fwd i <;> cases hi1 : fwd (i + 1)
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
      have h_bwd1 : ov i = shiftIncWord (v (i + 1)) (v i) (hfwd_false i hi) := by
        simp [ov, hi]
      have h_bwd2 : ov (i + 1) =
          shiftIncWord (v (i + 1 + 1)) (v (i + 1)) (hfwd_false (i + 1) hi1) := by
        simp [ov, hi1]
      rw [h_bwd1, h_bwd2]
      exact (adj_shiftIncWord_of_chain hm hn (hfwd_false (i + 1) hi1) (hfwd_false i hi)).symm
    · refine ⟨(fun h ↦ False.elim (Bool.noConfusion h)), fun _ ↦ ?_⟩
      have h_bwd : ov i = shiftIncWord (v (i + 1)) (v i) (hfwd_false i hi) := by
        simp [ov, hi]
      have h_fwd : ov (i + 1) =
          shiftIncWord (v (i + 1)) (v (i + 1 + 1)) (hfwd_true (i + 1) hi1) := by
        simp [ov, hi1]
      rw [h_bwd, h_fwd]
      exact shiftIncWord_eq_of_eq_left (hfwd_false i hi) (hfwd_true (i + 1) hi1)
    · refine ⟨(fun h ↦ False.elim (Bool.noConfusion h)), fun _ ↦ ?_⟩
      have h_fwd : ov i = shiftIncWord (v i) (v (i + 1)) (hfwd_true i hi) := by
        simp [ov, hi]
      have h_bwd : ov (i + 1) =
          shiftIncWord (v (i + 1 + 1)) (v (i + 1)) (hfwd_false (i + 1) hi1) := by
        simp [ov, hi1]
      rw [h_fwd, h_bwd]
      exact shiftIncWord_eq_of_eq_right (hfwd_true i hi) (hfwd_false (i + 1) hi1)
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
      have h_fwd1 : ov i = shiftIncWord (v i) (v (i + 1)) (hfwd_true i hi) := by
        simp [ov, hi]
      have h_fwd2 : ov (i + 1) =
          shiftIncWord (v (i + 1)) (v (i + 1 + 1)) (hfwd_true (i + 1) hi1) := by
        simp [ov, hi1]
      rw [h_fwd1, h_fwd2]
      exact adj_shiftIncWord_of_chain hm hn (hfwd_true i hi) (hfwd_true (i + 1) hi1)
  let idx : ℕ → Fin w.length := fun k ↦ ⟨k % w.length, Nat.mod_lt k hLpos⟩
  have hidx0 : idx 0 = 0 := Fin.ext (by simp [idx])
  have hidx_succ : ∀ k : ℕ, idx (k + 1) = idx k + 1 := fun k ↦ by
    apply Fin.ext
    simp [idx, Fin.val_add, Nat.mod_eq_of_lt hLgt1, Nat.add_mod]
  let walkTo : ∀ k : ℕ, { p : H.Walk (ov 0) (ov (idx k)) //
      Even p.length ↔ (Even k ↔ fwd 0 = fwd (idx k)) } :=
    fun k ↦ Nat.recOn k
      ⟨SimpleGraph.Walk.nil.copy rfl (congrArg ov hidx0.symm), by simp [hidx0]⟩
      fun k' ⟨p, hp⟩ ↦
        let ik : Fin w.length := idx k'
        have hcast : ik + 1 = idx (k' + 1) := (hidx_succ k').symm
        if heq : fwd ik = fwd (ik + 1) then
          ⟨(p.concat ((hstep_walk ik).1 heq)).copy rfl (congrArg ov hcast), by
            rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_concat, Nat.even_add_one,
              Nat.even_add_one, ← hcast, ← heq]
            tauto⟩
        else
          ⟨p.copy rfl (((hstep_walk ik).2 heq).trans (congrArg ov hcast)), by
            rw [SimpleGraph.Walk.length_copy, Nat.even_add_one, ← hcast]
            cases h0 : fwd 0 <;> cases ha : fwd ik <;> cases hb : fwd (ik + 1)
            all_goals simp_all⟩
  obtain ⟨p, hp⟩ := walkTo w.length
  have hcastL : idx w.length = 0 := Fin.ext (by simp [idx])
  let q : H.Walk (ov 0) (ov 0) := p.copy rfl (congrArg ov hcastL)
  have hq_even : Even q.length :=
    (SimpleGraph.isBipartite_iff_forall_walk_even.mp ih) (ov 0) q
  rw [show q.length = p.length from p.length_copy rfl _] at hq_even
  have hev_L : Even w.length := (hp.mp hq_even).mpr (congrArg fwd hcastL.symm)
  exact hnot_even hev_L

/-- For all `n ≥ 2` and `k ≤ 2 * m * n`, the increasing gap-word graph $S^<_m(n, k)$ is
bipartite. -/
theorem isBipartite_incSimplifiedDeBruijnGraph {m n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 * m * n) :
    (incSimplifiedDeBruijnGraph m n k).IsBipartite := by
  suffices h : ∀ t : ℕ, (incSimplifiedDeBruijnGraph m (t + 2) (2 * m * (t + 2))).IsBipartite by
    have hbase : (incSimplifiedDeBruijnGraph m n (2 * m * n)).IsBipartite := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 2 + t = t + 2 by omega]
      exact h t
    exact hbase.of_hom (incSimplifiedDeBruijnGraphEmbLe m n hk).toHom
  intro t
  induction t with
  | zero =>
    rw [show 2 * m * (0 + 2) = 4 * m by ring]
    exact isBipartite_incSimplifiedDeBruijnGraph_two_four_mul m
  | succ t ih =>
    by_cases hm : m = 0
    · subst hm
      rw [show 2 * 0 * (t + 1 + 2) = 0 by ring]
      exact isBipartite_inc_empty_zero (t + 1 + 2) (by omega)
    · exact isBipartite_inc_succ_of_isBipartite (Nat.pos_of_ne_zero hm) (by omega) ih

/-- For all `n ≥ 2` and `k ≤ 2 * m * n`, the decreasing gap-word graph $S^>_m(n, k)$ is
bipartite. -/
theorem isBipartite_decSimplifiedDeBruijnGraph {m n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 * m * n) :
    (decSimplifiedDeBruijnGraph m n k).IsBipartite :=
  (isBipartite_decSimplifiedDeBruijnGraph_iff_inc m n k).mpr
    (isBipartite_incSimplifiedDeBruijnGraph hn hk)

end BipartiteSubgraphs

/-! ### 5. Sharpness and Boundary Witnesses -/

section Witnesses

/-- Sharpness witness: $S^<_1(2, 5)$ is not bipartite, containing the 5-cycle
`01 - 12 - 23 - 34 - 13 - 01`. -/
theorem not_isBipartite_incSimplifiedDeBruijnGraph_1_2_5 :
    ¬ (incSimplifiedDeBruijnGraph 1 2 5).IsBipartite := by
  let G := incSimplifiedDeBruijnGraph 1 2 5
  let v01 : incGapWordSet 1 2 5 := ⟨⟨DeBruijnVertex.mk [0, 1] rfl, by decide⟩, by decide⟩
  let v12 : incGapWordSet 1 2 5 := ⟨⟨DeBruijnVertex.mk [1, 2] rfl, by decide⟩, by decide⟩
  let v23 : incGapWordSet 1 2 5 := ⟨⟨DeBruijnVertex.mk [2, 3] rfl, by decide⟩, by decide⟩
  let v34 : incGapWordSet 1 2 5 := ⟨⟨DeBruijnVertex.mk [3, 4] rfl, by decide⟩, by decide⟩
  let v13 : incGapWordSet 1 2 5 := ⟨⟨DeBruijnVertex.mk [1, 3] rfl, by decide⟩, by decide⟩
  let w : G.Walk v01 v01 :=
    .cons (by decide : G.Adj v01 v12) <|
    .cons (by decide : G.Adj v12 v23) <|
    .cons (by decide : G.Adj v23 v34) <|
    .cons (by decide : G.Adj v34 v13) <|
    .cons (by decide : G.Adj v13 v01) .nil
  intro h
  have hev := (SimpleGraph.isBipartite_iff_forall_walk_even.mp h) v01 w
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hev
  revert hev; decide

/-- Sharpness witness: $S^<_1(3, 7)$ is not bipartite, containing the 7-cycle
`012 - 123 - 234 - 345 - 456 - 245 - 124 - 012`. -/
theorem not_isBipartite_incSimplifiedDeBruijnGraph_1_3_7 :
    ¬ (incSimplifiedDeBruijnGraph 1 3 7).IsBipartite := by
  let G := incSimplifiedDeBruijnGraph 1 3 7
  let v012 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [0, 1, 2] rfl, by decide⟩, by decide⟩
  let v123 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [1, 2, 3] rfl, by decide⟩, by decide⟩
  let v234 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [2, 3, 4] rfl, by decide⟩, by decide⟩
  let v345 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [3, 4, 5] rfl, by decide⟩, by decide⟩
  let v456 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [4, 5, 6] rfl, by decide⟩, by decide⟩
  let v245 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [2, 4, 5] rfl, by decide⟩, by decide⟩
  let v124 : incGapWordSet 1 3 7 := ⟨⟨DeBruijnVertex.mk [1, 2, 4] rfl, by decide⟩, by decide⟩
  let w : G.Walk v012 v012 :=
    .cons (by decide : G.Adj v012 v123) <|
    .cons (by decide : G.Adj v123 v234) <|
    .cons (by decide : G.Adj v234 v345) <|
    .cons (by decide : G.Adj v345 v456) <|
    .cons (by decide : G.Adj v456 v245) <|
    .cons (by decide : G.Adj v245 v124) <|
    .cons (by decide : G.Adj v124 v012) .nil
  intro h
  have hev := (SimpleGraph.isBipartite_iff_forall_walk_even.mp h) v012 w
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hev
  revert hev; decide

/-- Boundary sharpness witness: at `m = 0`, $S^<_0(2, 3)$ contains the triangle `{01, 11, 12}`
and is therefore not triangle-free. -/
theorem not_cliqueFree_three_incSimplifiedDeBruijnGraph_zero_two_three :
    ¬ (incSimplifiedDeBruijnGraph 0 2 3).CliqueFree 3 := by
  classical
  let G := incSimplifiedDeBruijnGraph 0 2 3
  let v01 : incGapWordSet 0 2 3 := ⟨⟨DeBruijnVertex.mk [0, 1] rfl, by decide⟩, by decide⟩
  let v11 : incGapWordSet 0 2 3 := ⟨⟨DeBruijnVertex.mk [1, 1] rfl, by decide⟩, by decide⟩
  let v12 : incGapWordSet 0 2 3 := ⟨⟨DeBruijnVertex.mk [1, 2] rfl, by decide⟩, by decide⟩
  intro h
  have hcl : G.IsNClique 3 {v01, v11, v12} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  exact h {v01, v11, v12} hcl

/-- Boundary sharpness witness: at `n = 1`, $S^<_1(1, 3)$ is $K_3$ on `{0, 1, 2}` and is
therefore not triangle-free. -/
theorem not_cliqueFree_three_incSimplifiedDeBruijnGraph_one_one_three :
    ¬ (incSimplifiedDeBruijnGraph 1 1 3).CliqueFree 3 := by
  classical
  let G := incSimplifiedDeBruijnGraph 1 1 3
  let v0 : incGapWordSet 1 1 3 := ⟨⟨DeBruijnVertex.mk [0] rfl, by decide⟩, by decide⟩
  let v1 : incGapWordSet 1 1 3 := ⟨⟨DeBruijnVertex.mk [1] rfl, by decide⟩, by decide⟩
  let v2 : incGapWordSet 1 1 3 := ⟨⟨DeBruijnVertex.mk [2] rfl, by decide⟩, by decide⟩
  intro h
  have hcl : G.IsNClique 3 {v0, v1, v2} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  exact h {v0, v1, v2} hcl

/-- Boundary sharpness witness: at `n = 1`, $S^<_2(1, 4)$ is $K_4$ (even though `4 ≤ 2 * 2 * 1`)
and is therefore not bipartite. -/
theorem not_isBipartite_incSimplifiedDeBruijnGraph_2_1_4 :
    ¬ (incSimplifiedDeBruijnGraph 2 1 4).IsBipartite := by
  let G := incSimplifiedDeBruijnGraph 2 1 4
  let v0 : incGapWordSet 2 1 4 := ⟨⟨DeBruijnVertex.mk [0] rfl, by decide⟩, by decide⟩
  let v1 : incGapWordSet 2 1 4 := ⟨⟨DeBruijnVertex.mk [1] rfl, by decide⟩, by decide⟩
  let v2 : incGapWordSet 2 1 4 := ⟨⟨DeBruijnVertex.mk [2] rfl, by decide⟩, by decide⟩
  let w : G.Walk v0 v0 :=
    .cons (by decide : G.Adj v0 v1) <|
    .cons (by decide : G.Adj v1 v2) <|
    .cons (by decide : G.Adj v2 v0) .nil
  intro h
  have hev := (SimpleGraph.isBipartite_iff_forall_walk_even.mp h) v0 w
  simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hev
  revert hev; decide

end Witnesses

end Papers.arxiv_2312_10377
