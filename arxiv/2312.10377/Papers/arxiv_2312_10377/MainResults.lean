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

public import Papers.arxiv_2312_10377.NonRepresentable
public import Papers.arxiv_2312_10377.PetyukS33
public import Papers.arxiv_2312_10377.SlopeSignature
public import Papers.arxiv_2312_10377.Bipartite
public import Papers.arxiv_2312_10377.OddCases
public import Papers.arxiv_2312_10377.EvenCases
public import PaperLib.Combinatorics.Digraph.Unilateral

/-!
# Main Theorems and Embedding-Method Remarks (`arXiv:2312.10377`)

This module assembles the top-level theorems, structural reduction remarks, adjacency-matrix
shortcutting-path characterization, and intended-domain witnesses from Sumin Huang, Sergey
Kitaev, and Artem Pyatkin, "An embedding technique in the study of word-representabiliy of graphs"
(`arXiv:2312.10377v1`), formalized under standard Lean axioms:

1. **Petyuk's baseline classification (`petyuk_simplifiedDeBruijnGraph_classification`)**:
   Assembles the full $n \in \mathbb{N}, k \ge 3$ classification for $S(n, 2) \simeq_g S_0(n, 2)$
   (word-representable), $S(2, k) \simeq_g S_0(2, k)$ (non-word-representable), and
   $S(3, k) \simeq_g S_0(3, k)$ (non-word-representable).
2. **Word-representability of $SP(n)$ (`simplifiedOverlappingPermGraph_wordRepresentable`)**:
   Every simplified graph of overlapping permutations $SP(n)$ is word-representable.
3. **Word-representability of $S_m(n, k)$ (`subSimplifiedDeBruijnGraph_wordRepresentable_dichotomy`,
   `isWordRepresentable_subSimplifiedDeBruijnGraph_two_iff`)**:
   Unifies the $n = 2$ dichotomy ($k \le 3m$), the $n = 3$ bound ($k \le 4m$), the $n = 4$ bound
   ($k \le 5m$), and the general $n \ge 5$ bound ($k \le 2mn$).
4. **Embedding-method remarks**:
   - Subgraph downward reduction (`subSimplifiedDeBruijnGraphEmb`,
     `not_isWordRepresentable_sub_and_simplified_of_le`,
     `petyukConjecture_of_forall_exists_sub_not_isWordRepresentable`): non-word-representability
     of $S_m(n, k')$ implies non-word-representability of $S_m(n, k)$ and $S(n, k)$ for all
     $k \ge k'$, and finding a non-word-representable $S_m(n, 3)$ for every $n \ge 4$ implies
     `SimpleGraph.PetyukConjecture`.
   - Adjacency-matrix shortcutting-path criterion (`adjMatrix_pos_and_pow_pos_iff_walk`,
     `adjMatrix_pos_and_pow_pos_iff_directedPath`): in a finite (acyclic) digraph $D$ with $(0,1)$
     adjacency matrix $M$, a directed walk (simple directed path when $D$ is acyclic) of length
     $p$ from $u$ to $v$ with shortcutting arc $(u, v)$ exists iff $0 < M_{uv}$ and
     $0 < (M^p)_{uv}$.
5. **Intended-domain non-vacuity and sharpness witnesses (`intended_domain_witnesses`)**:
   Jointly verifies non-degenerate parameters across $SP(3)$, $S_1(4, 5)$, $S_1(5, 10)$,
   $S(3, 2)$ vs $S(3, 3)$, $S_1(2, 3)$ vs $S_1(2, 4)$, and the matrix criterion on Figure 4's
   10-vertex digraph `H₄Digraph`.

## Main declarations

- `petyuk_simplifiedDeBruijnGraph_classification`
- `simplifiedOverlappingPermGraph_wordRepresentable`
- `subSimplifiedDeBruijnGraph_wordRepresentable_le_four`
- `subSimplifiedDeBruijnGraph_not_wordRepresentable_two`
- `subSimplifiedDeBruijnGraph_wordRepresentable_ge_five`
- `subSimplifiedDeBruijnGraph_wordRepresentable_dichotomy`
- `isWordRepresentable_subSimplifiedDeBruijnGraph_two_iff`
- `subSimplifiedDeBruijnGraphEmb`, `not_isWordRepresentable_simplifiedDeBruijnGraph_of_sub`,
  `not_isWordRepresentable_sub_and_simplified_of_le`,
  `petyukConjecture_of_forall_exists_sub_not_isWordRepresentable`
- `adjMatrix_pos_and_pow_pos_iff_walk`, `adjMatrix_pos_and_pow_pos_iff_directedPath`
- `intended_domain_witnesses`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 1.3 (`\label{S0n2-thm}`): `petyuk_simplifiedDeBruijnGraph_classification`.
- Section 1.4 (`\label{conj}` & L343 reduction remark): `subSimplifiedDeBruijnGraphEmb`,
  `not_isWordRepresentable_simplifiedDeBruijnGraph_of_sub`,
  `not_isWordRepresentable_sub_and_simplified_of_le`,
  `petyukConjecture_of_forall_exists_sub_not_isWordRepresentable`.
- Section 1.4 (L361–362 matrix remark): `adjMatrix_pos_and_pow_pos_iff_walk`,
  `adjMatrix_pos_and_pow_pos_iff_directedPath`.
- Section 1.4 (`\label{thmspn}`): `simplifiedOverlappingPermGraph_wordRepresentable`.
- Section 1.4 (`\label{thmsnk}`) & Section 5 (Conclusion):
  `subSimplifiedDeBruijnGraph_wordRepresentable_le_four`,
  `subSimplifiedDeBruijnGraph_not_wordRepresentable_two`,
  `subSimplifiedDeBruijnGraph_wordRepresentable_ge_five`,
  `subSimplifiedDeBruijnGraph_wordRepresentable_dichotomy`,
  `isWordRepresentable_subSimplifiedDeBruijnGraph_two_iff`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

open SimpleGraph

/-! ### 1. Baseline Classification for $S(n, 2)$, $S(2, k)$, and $S(3, k)$ -/

section MainTheorems

/-- For every `n : ℕ` and `k ≥ 3`, $S(n, 2) \simeq_g S_0(n, 2)$ is word-representable, while
$S(2, k) \simeq_g S_0(2, k)$ and $S(3, k) \simeq_g S_0(3, k)$ are not word-representable. -/
theorem petyuk_simplifiedDeBruijnGraph_classification {n k : ℕ} (hk : 3 ≤ k) :
    ((simplifiedDeBruijnGraph (Fin 2) n).IsWordRepresentable ∧
        (subSimplifiedDeBruijnGraph 0 n 2).IsWordRepresentable) ∧
      (¬ (simplifiedDeBruijnGraph (Fin k) 2).IsWordRepresentable ∧
        ¬ (subSimplifiedDeBruijnGraph 0 2 k).IsWordRepresentable) ∧
      (¬ (simplifiedDeBruijnGraph (Fin k) 3).IsWordRepresentable ∧
        ¬ (subSimplifiedDeBruijnGraph 0 3 k).IsWordRepresentable) :=
  ⟨⟨isWordRepresentable_simplifiedDeBruijnGraph_two n,
      isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two n⟩,
    ⟨not_isWordRepresentable_simplifiedDeBruijnGraph_two_of_le hk,
      not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_two hk⟩,
    ⟨not_isWordRepresentable_simplifiedDeBruijnGraph_three_of_le hk,
      not_isWordRepresentable_subSimplifiedDeBruijnGraph_zero_three_of_le hk⟩⟩

/-- For every `n : ℕ`, the simplified graph of overlapping permutations $SP(n)$ is
word-representable. -/
theorem simplifiedOverlappingPermGraph_wordRepresentable (n : ℕ) :
    (overlappingPermGraph n).IsWordRepresentable :=
  overlappingPermGraph_isWordRepresentable n

/-- For `n ∈ {2, 3, 4}` and `k ≤ (n + 1) * m`, the gap-word simplified de Bruijn graph
$S_m(n, k)$ is word-representable. -/
theorem subSimplifiedDeBruijnGraph_wordRepresentable_le_four {m n k : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 4) (hk : k ≤ (n + 1) * m) :
    (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable := by
  rcases hn with rfl | rfl | rfl
  · exact subSimplifiedDeBruijnGraph_two_isWordRepresentable hk
  · exact isWordRepresentable_subSimplifiedDeBruijnGraph_three hk
  · exact isWordRepresentable_subSimplifiedDeBruijnGraph_four hk

/-- For `m ≥ 1` and `k ≥ 3 * m + 1`, the gap-word simplified de Bruijn graph $S_m(2, k)$ is not
word-representable. -/
theorem subSimplifiedDeBruijnGraph_not_wordRepresentable_two {m k : ℕ} (hm : 1 ≤ m)
    (hk : 3 * m + 1 ≤ k) : ¬ (subSimplifiedDeBruijnGraph m 2 k).IsWordRepresentable :=
  not_isWordRepresentable_subSimplifiedDeBruijnGraph_two_of_le hm hk

/-- For `n ≥ 5` and `k ≤ 2 * m * n`, the gap-word simplified de Bruijn graph $S_m(n, k)$ is
word-representable. -/
theorem subSimplifiedDeBruijnGraph_wordRepresentable_ge_five {m n k : ℕ} (hn : 5 ≤ n)
    (hk : k ≤ 2 * m * n) : (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable := by
  rcases Nat.even_or_odd n with he | ho
  · have hn6 : 6 ≤ n := by rcases he with ⟨r, rfl⟩; omega
    exact isWordRepresentable_subSimplifiedDeBruijnGraph_even he hn6 hk
  · exact isWordRepresentable_subSimplifiedDeBruijnGraph_odd ho hn hk

/-- Complete unified dichotomy for word-representability of $S_m(n, k)$ across `n ∈ {2, 3, 4}`
(with the exact threshold at `n = 2`) and `n ≥ 5`. -/
theorem subSimplifiedDeBruijnGraph_wordRepresentable_dichotomy (m n k : ℕ) :
    ((n = 2 ∨ n = 3 ∨ n = 4) → k ≤ (n + 1) * m →
        (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable) ∧
      (1 ≤ m → 3 * m + 1 ≤ k → ¬ (subSimplifiedDeBruijnGraph m 2 k).IsWordRepresentable) ∧
      (5 ≤ n → k ≤ 2 * m * n → (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable) :=
  ⟨fun hn hk ↦ subSimplifiedDeBruijnGraph_wordRepresentable_le_four hn hk,
    fun hm hk ↦ subSimplifiedDeBruijnGraph_not_wordRepresentable_two hm hk,
    fun hn hk ↦ subSimplifiedDeBruijnGraph_wordRepresentable_ge_five hn hk⟩

/-- Exact characterization at `n = 2` and `m ≥ 1`: $S_m(2, k)$ is word-representable if and only
if `k ≤ 3 * m`. -/
theorem isWordRepresentable_subSimplifiedDeBruijnGraph_two_iff {m k : ℕ} (hm : 1 ≤ m) :
    (subSimplifiedDeBruijnGraph m 2 k).IsWordRepresentable ↔ k ≤ 3 * m := by
  refine ⟨fun h ↦ ?_, subSimplifiedDeBruijnGraph_two_isWordRepresentable⟩
  by_contra hlt
  exact not_isWordRepresentable_subSimplifiedDeBruijnGraph_two_of_le hm (by omega) h

end MainTheorems

/-! ### 2. Downward Embedding Reduction and Adjacency-Matrix Shortcutting Criterion -/

section Remarks

/-- Canonical induced graph embedding of $S_m(n, k)$ into $S(n, k)$ via subtype inclusion. -/
def subSimplifiedDeBruijnGraphEmb (m n k : ℕ) :
    subSimplifiedDeBruijnGraph m n k ↪g simplifiedDeBruijnGraph (Fin k) n where
  toFun u := u.1
  inj' _ _ h := Subtype.ext h
  map_rel_iff' := Iff.rfl

/-- Underlying vertex of `subSimplifiedDeBruijnGraphEmb m n k u`. -/
@[simp, grind =]
lemma subSimplifiedDeBruijnGraphEmb_apply (m n k : ℕ) (u : GapWordVertex m n k) :
    subSimplifiedDeBruijnGraphEmb m n k u = u.1 := rfl

/-- If $S_m(n, k)$ is not word-representable, then $S(n, k)$ is not word-representable. -/
theorem not_isWordRepresentable_simplifiedDeBruijnGraph_of_sub {m n k : ℕ}
    (hnot : ¬ (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable) :
    ¬ (simplifiedDeBruijnGraph (Fin k) n).IsWordRepresentable :=
  fun h ↦ hnot (h.of_embedding (subSimplifiedDeBruijnGraphEmb m n k))

/-- If $S_m(n, k')$ is not word-representable and `k' ≤ k`, then both $S_m(n, k)$ and $S(n, k)$
are not word-representable. -/
theorem not_isWordRepresentable_sub_and_simplified_of_le {m n k' k : ℕ} (hk : k' ≤ k)
    (hnot : ¬ (subSimplifiedDeBruijnGraph m n k').IsWordRepresentable) :
    ¬ (subSimplifiedDeBruijnGraph m n k).IsWordRepresentable ∧
      ¬ (simplifiedDeBruijnGraph (Fin k) n).IsWordRepresentable :=
  have hsub := not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le hk hnot
  ⟨hsub, not_isWordRepresentable_simplifiedDeBruijnGraph_of_sub hsub⟩

/-- Downward subgraph criterion for `SimpleGraph.PetyukConjecture`: if for every `n ≥ 4` there
exists `m : ℕ` such that $S_m(n, 3)$ is not word-representable, then
`SimpleGraph.PetyukConjecture` holds. -/
theorem petyukConjecture_of_forall_exists_sub_not_isWordRepresentable
    (h : ∀ n : ℕ, 4 ≤ n → ∃ m : ℕ, ¬ (subSimplifiedDeBruijnGraph m n 3).IsWordRepresentable) :
    SimpleGraph.PetyukConjecture := by
  rw [SimpleGraph.petyukConjecture_iff_three]
  intro n hn
  obtain ⟨m, hm⟩ := h n hn
  exact not_isWordRepresentable_simplifiedDeBruijnGraph_of_sub hm

private lemma adjMatrix_nat_pos_iff_adj {V : Type*} (D : Digraph V) (u v : V) :
    0 < D.adjMatrix ℕ u v ↔ D.Adj u v := by
  classical
  rw [Digraph.adjMatrix_apply]
  split_ifs with h
  · exact iff_of_true Nat.zero_lt_one h
  · exact iff_of_false (Nat.lt_irrefl 0) h

/-- In any finite digraph `D`, both `D.adjMatrix ℕ u v` and `(D.adjMatrix ℕ ^ p) u v` are strictly
positive if and only if `(u, v)` is an arc of `D` and there exists a `p`-step directed walk
`(x₀, ..., x_p)` from `u` to `v` in `D`. -/
theorem adjMatrix_pos_and_pow_pos_iff_walk {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (p : ℕ) (u v : V) :
    0 < D.adjMatrix ℕ u v ∧ 0 < (D.adjMatrix ℕ ^ p) u v ↔
      D.Adj u v ∧ ∃ l : List V,
        l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.length = p + 1 := by
  rw [adjMatrix_nat_pos_iff_adj, Digraph.adjMatrix_pow_nat_pos_iff]

/-- In a finite acyclic digraph `D`, both `D.adjMatrix ℕ u v` and `(D.adjMatrix ℕ ^ p) u v` are
strictly positive if and only if `(u, v)` is a shortcutting arc of `D` and there exists a simple
directed path of `p` edges (`p + 1` vertices) from `u` to `v` in `D`. -/
theorem adjMatrix_pos_and_pow_pos_iff_directedPath {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) (p : ℕ) (u v : V) :
    0 < D.adjMatrix ℕ u v ∧ 0 < (D.adjMatrix ℕ ^ p) u v ↔
      D.Adj u v ∧ ∃ l : List V, D.IsDirectedPathFromTo l u v ∧ l.length = p + 1 := by
  rw [adjMatrix_pos_and_pow_pos_iff_walk]
  refine and_congr Iff.rfl ⟨fun ⟨l, hch, hhd, hgl, hlen⟩ ↦ ?_,
    fun ⟨l, hp, hlen⟩ ↦ ⟨l, hp.isDirectedPath.isChain, hp.head?_eq, hp.getLast?_eq, hlen⟩⟩
  let l' : D.finsetWalkLists p u v :=
    ⟨l, Digraph.mem_finsetWalkLists_iff.mpr ⟨hch, hhd, hgl, hlen⟩⟩
  let w := (D.arrowWalkLengthEquiv p u v).symm l'
  have hw_path : w.1.IsPath := hD.isPath_arrowWalk w.1
  rw [TauCeti.ArrowWalk.isPath_def, Digraph.vertices_arrowWalkLengthEquiv_symm_apply] at hw_path
  exact ⟨l, ⟨⟨List.ne_nil_of_length_pos (by omega), hw_path, hch⟩, hhd, hgl⟩, hlen⟩

end Remarks

/-! ### 3. Intended-Domain Joint Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete intended-domain verification across non-degenerate instances of $SP(n)$, $S_m(n, k)$,
$S(n, k)$, the `n = 2` threshold dichotomy, and the adjacency-matrix shortcutting criterion on the
ten-vertex acyclic digraph `H₄Digraph`. -/
theorem intended_domain_witnesses :
    (overlappingPermGraph 3).IsWordRepresentable ∧
      (subSimplifiedDeBruijnGraph 1 4 5).IsWordRepresentable ∧
      (subSimplifiedDeBruijnGraph 1 5 10).IsWordRepresentable ∧
      ((simplifiedDeBruijnGraph (Fin 2) 3).IsWordRepresentable ∧
        ¬ (simplifiedDeBruijnGraph (Fin 3) 3).IsWordRepresentable) ∧
      ((subSimplifiedDeBruijnGraph 1 2 3).IsWordRepresentable ∧
        ¬ (subSimplifiedDeBruijnGraph 1 2 4).IsWordRepresentable) ∧
      (0 < H₄Digraph.adjMatrix ℕ 3 5 ∧ 0 < (H₄Digraph.adjMatrix ℕ ^ 3) 3 5) := by
  refine ⟨simplifiedOverlappingPermGraph_wordRepresentable 3,
    subSimplifiedDeBruijnGraph_wordRepresentable_le_four (Or.inr (Or.inr rfl)) (by decide),
    subSimplifiedDeBruijnGraph_wordRepresentable_ge_five (by decide) (by decide),
    ⟨(petyuk_simplifiedDeBruijnGraph_classification (n := 3) (k := 3) (by decide)).1.1,
      (petyuk_simplifiedDeBruijnGraph_classification (n := 3) (k := 3) (by decide)).2.2.1⟩,
    ⟨(isWordRepresentable_subSimplifiedDeBruijnGraph_two_iff (m := 1) (k := 3) le_rfl).mpr
        (by decide),
      fun h ↦ absurd ((isWordRepresentable_subSimplifiedDeBruijnGraph_two_iff
        (m := 1) (k := 4) le_rfl).mp h) (by decide)⟩, ?_⟩
  have hstep : ∀ ⦃a b : Fin 10⦄, H₄Digraph.Adj a b → r₄ a < r₄ b := by decide
  have hacyc : H₄Digraph.IsAcyclic := by
    intro v hv
    have hlt : ∀ {a b : Fin 10}, Relation.TransGen H₄Digraph.Adj a b → r₄ a < r₄ b := by
      intro a b h
      induction h with
      | single hab => exact hstep hab
      | tail _ hbc ih => exact lt_trans ih (hstep hbc)
    exact lt_irrefl (r₄ v) (hlt hv)
  refine (adjMatrix_pos_and_pow_pos_iff_directedPath hacyc 3 3 5).mpr
    ⟨by decide, [3, 0, 8, 5], ⟨⟨by decide, by decide, ?_⟩, rfl, rfl⟩, rfl⟩
  exact List.isChain_cons_cons.mpr ⟨by decide,
    List.isChain_cons_cons.mpr ⟨by decide,
      List.isChain_cons_cons.mpr ⟨by decide, List.isChain_singleton _⟩⟩⟩

end Witnesses

end Papers.arxiv_2312_10377
