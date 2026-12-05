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

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Papers.arxiv_2312_08691.AlternatingChains

/-!
# The Graphical Group Inverse Formula and Existence Criterion

This module proves the group-inverse identities, existence criterion, and graphical entry
formula for matrices with strongly connected digraphs in class $\mathcal{D}$ from Sections 1–3 of
Raju Nandi's preprint (`arXiv:2312.08691`):

1. **The graphical numerator matrix $X = (\mu_{ij})$ (`graphicalNumeratorMatrix`)** and exact
   formulas for its entries across vertex-type pairs (`muEntry_of_isNonPendant`,
   `muEntry_pendant_neighbor`, `muEntry_neighbor_pendant`, `altChain_pendant_pendant_iff`,
   `muEntry_pendant_pendant_adj`), together with transpose duality `muEntry_transpose`.
2. **Matrix identities over any commutative ring (`3 ≤ Fintype.card V` and `Fintype.card V = 2`
   combined)**:
   - `IsClassD.mul_graphicalNumeratorMatrix_apply` and `IsClassD.mul_drazinInverse_apply`
     (Corollary 2.8): exact formulas for $(A X)_{ij}$ and $(A A^{\#})_{ij}$, plus Remark 2.9
     (`mul_graphicalNumeratorMatrix_ne_zero_only_pendant_common_neighbor`).
   - `IsClassD.mul_graphicalNumeratorMatrix_comm` (Lemma 2.7): $A X = X A$.
   - `IsClassD.mul_graphicalNumeratorMatrix_mul` (Lemma 2.10): $A X A = \Delta_A A$.
   - `IsClassD.graphicalNumeratorMatrix_mul_graphicalNumeratorMatrix` (Lemma 2.11):
     $X A X = \Delta_A X$.
3. **Existence and main entry formula over any field**:
   - `IsClassD.isGroupInvertible_iff_deltaMatrix_ne_zero` (Proposition 2.5): $A^{\#}$ exists if
     and only if $\Delta_A \neq 0$.
   - `IsClassD.drazinInverse_eq_deltaMatrix_inv_smul` (Theorem 1.4): when $\Delta_A \neq 0$,
     $A^{\#} = \Delta_A^{-1} X$, i.e. $(A^{\#})_{ij} = \mu_{ij} / \Delta_A$.
   - `IsClassD.drazinInverse_ne_zero_of_isMaximallyMatchable` (Corollary 3.2): when
     $\Delta_A \neq 0$ and `i, j` are maximally matchable, $(A^{\#})_{ij} \neq 0$.

## Main declarations

* `Papers.arxiv_2312_08691.graphicalNumeratorMatrix`
* `Papers.arxiv_2312_08691.IsClassD.mul_graphicalNumeratorMatrix_comm`
* `Papers.arxiv_2312_08691.IsClassD.mul_graphicalNumeratorMatrix_mul`
* `Papers.arxiv_2312_08691.IsClassD.graphicalNumeratorMatrix_mul_graphicalNumeratorMatrix`
* `Papers.arxiv_2312_08691.IsClassD.isGroupInvertible_iff_deltaMatrix_ne_zero`
* `Papers.arxiv_2312_08691.IsClassD.drazinInverse_eq_deltaMatrix_inv_smul`
* `Papers.arxiv_2312_08691.IsClassD.mul_drazinInverse_apply`
* `Papers.arxiv_2312_08691.IsClassD.drazinInverse_ne_zero_of_isMaximallyMatchable`
-/

@[expose] public section

namespace Papers.arxiv_2312_08691

/-! ### 1. The Matrix $X$, Entrywise Formulas, and Transpose Symmetry -/

section GraphicalNumerator

variable {V R : Type*}

/-- The graphical numerator matrix $X = (\mu_{ij})$ associated to `A : Matrix V V R`. -/
noncomputable def graphicalNumeratorMatrix [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) : Matrix V V R :=
  Matrix.of fun i j ↦ muEntry A i j

/-- Definitional unfolding of `graphicalNumeratorMatrix`. -/
lemma graphicalNumeratorMatrix_def [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R) :
    graphicalNumeratorMatrix A = Matrix.of (fun i j ↦ muEntry A i j) := rfl

/-- Entry lookup for `graphicalNumeratorMatrix`. -/
@[simp, grind =] theorem graphicalNumeratorMatrix_apply [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (i j : V) :
    graphicalNumeratorMatrix A i j = muEntry A i j := rfl

/-- In `D ∈ \mathcal{D}`, if `i` and `j` are both non-pendant, they are not maximally matchable. -/
theorem IsClassD.not_isMaximallyMatchable_of_isNonPendant [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : IsClassD D) {i j : V} (hi : IsNonPendant D i) (hj : IsNonPendant D j) :
    ¬ IsMaximallyMatchable D i j := by
  rintro ⟨M, hM⟩
  obtain ⟨hMmax, L, hL, halt⟩ := mem_matchingChainMatchings_iff.mp hM
  have hMmax' : IsMaximumMatching D M := mem_maxMatchings_iff.mp hMmax
  rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax' hL halt with h2 | h4
  · have hpc := hD.isPendantCycle_of_length_two_altChain hMmax' hL halt h2
    rcases (isPendantCycle_mk_iff.mp hpc).2 with hip | hjp
    · exact hi hip
    · exact hj hjp
  · exact hi (hD.isPendant_endpoints_of_length_four_altChain hMmax' hL halt h4).1

/-- In `D ∈ \mathcal{D}`, any two non-pendant vertices have `muEntry A i j = 0`. -/
theorem IsClassD.muEntry_of_isNonPendant [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A)) {i j : V}
    (hi : IsNonPendant (matrixDigraph A) i) (hj : IsNonPendant (matrixDigraph A) j) :
    muEntry A i j = 0 :=
  muEntry_of_not_isMaximallyMatchable (hD.not_isMaximallyMatchable_of_isNonPendant hi hj)

/-- If `i` is pendant with unique neighbor `q`, and `j` is non-pendant with `j ≠ q`, then `i` and
`j` are not maximally matchable in `D ∈ \mathcal{D}`. -/
theorem IsClassD.not_isMaximallyMatchable_pendant_nonPendant_ne [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : IsClassD D) {i q j : V} (hi : IsPendant D i) (hiq : D.Adj i q)
    (hj : IsNonPendant D j) (hjq : j ≠ q) :
    ¬ IsMaximallyMatchable D i j := by
  rintro ⟨M, hM⟩
  obtain ⟨hMmax, L, hL, halt⟩ := mem_matchingChainMatchings_iff.mp hM
  have hMmax' : IsMaximumMatching D M := mem_maxMatchings_iff.mp hMmax
  rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax' hL halt with h2 | h4
  · match L with
    | [a, b] =>
      have ha : a = i := by simpa using hL.2.2.1
      have hb : b = j := by simpa using hL.2.2.2.1
      have hij : D.Adj i j := by
        rw [← ha, ← hb]
        exact ((List.isChain_cons_cons.mp hL.2.2.2.2).1).adj
      exact hjq (hi.eq_of_adj hD.isSimpleSymmetric hij hiq)
    | [] | [_] | _ :: _ :: _ :: _ => simp at h2
  · exact hj (hD.isPendant_endpoints_of_length_four_altChain hMmax' hL halt h4).2

/-- If `i` is pendant with unique neighbor `q` in `D(A) ∈ \mathcal{D}`, then `muEntry A i q`
equals `(A i q) * ∑ M ∈ matchingChainMatchings (matrixDigraph A) i q, betaBar A i q M`. -/
theorem IsClassD.muEntry_pendant_neighbor [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A)) {i q : V}
    (hi : IsPendant (matrixDigraph A) i) (hqi : (matrixDigraph A).Adj q i) :
    muEntry A i q =
      A i q * ∑ M ∈ matchingChainMatchings (matrixDigraph A) i q, betaBar A i q M := by
  classical
  have hi_mem : i ∈ pendantNeighbors (matrixDigraph A) q :=
    mem_pendantNeighbors_iff.mpr ⟨hi, hqi⟩
  by_cases hm : IsMaximallyMatchable (matrixDigraph A) i q
  · obtain ⟨M, hM⟩ := id hm
    have hM' : M ∈ matchedMaxMatchings (matrixDigraph A) i := by
      rwa [← hD.matchingChainMatchings_pendant_eq hi_mem]
    have halt : altChain (matrixDigraph A) i q = [i, q] := hD.altChain_pendant hi_mem hM'
    rw [muEntry_def, betaEntry_of_isMaximallyMatchable hm]
    simp only [halt, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.sub_self, Nat.zero_div, pow_zero, one_mul, chainPathProd_pair]
  · have hno : matchingChainMatchings (matrixDigraph A) i q = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hm
    simp [muEntry_of_not_isMaximallyMatchable hm, hno]

/-- Symmetric version: `muEntry A q i` equals
`(A q i) * ∑ M ∈ matchingChainMatchings (matrixDigraph A) i q, betaBar A i q M` when `i` is a
pendant neighbor of `q`. -/
theorem IsClassD.muEntry_neighbor_pendant [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A)) {q i : V}
    (hi : IsPendant (matrixDigraph A) i) (hqi : (matrixDigraph A).Adj q i) :
    muEntry A q i =
      A q i * ∑ M ∈ matchingChainMatchings (matrixDigraph A) i q, betaBar A i q M := by
  classical
  have hi_mem : i ∈ pendantNeighbors (matrixDigraph A) q :=
    mem_pendantNeighbors_iff.mpr ⟨hi, hqi⟩
  by_cases hm : IsMaximallyMatchable (matrixDigraph A) q i
  · have hmiq : IsMaximallyMatchable (matrixDigraph A) i q :=
      (isMaximallyMatchable_comm _ _ _).mp hm
    obtain ⟨M, hM⟩ := hmiq
    have hM' : M ∈ matchedMaxMatchings (matrixDigraph A) i := by
      rwa [← hD.matchingChainMatchings_pendant_eq hi_mem]
    have halt : altChain (matrixDigraph A) q i = [q, i] := by
      rw [hD.altChain_reverse ((isMaximallyMatchable_comm _ _ _).mp hm),
        hD.altChain_pendant hi_mem hM']
      rfl
    rw [muEntry_def, betaEntry_of_isMaximallyMatchable hm]
    simp only [halt, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.sub_self, Nat.zero_div, pow_zero, one_mul, chainPathProd_pair]
    rw [matchingChainMatchings_comm]
    refine congrArg (A q i * ·) (Finset.sum_congr rfl fun M _ ↦ hD.betaBar_comm i q M)
  · have hmiq : ¬ IsMaximallyMatchable (matrixDigraph A) i q := by
      rwa [isMaximallyMatchable_comm]
    have hno : matchingChainMatchings (matrixDigraph A) i q = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hmiq
    simp [muEntry_of_not_isMaximallyMatchable hm, hno]

/-- Existence of the length-4 alternating cycle chain `[p, q, z, j]` when `p` is a pendant
neighbor of `q`, `j` is a pendant neighbor of `z ≠ q`, and `q` is adjacent to `z`. -/
theorem IsClassD.isMaximallyMatchable_pendant_four [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {p q z j : V} (hp : IsPendant D p) (hqp : D.Adj q p) (hj : IsPendant D j) (hzj : D.Adj z j)
    (hqz : q ≠ z) (hadj : D.Adj q z) :
    IsCycleChain D p j [p, q, z, j] ∧
      ∃ M ∈ maxMatchings D, IsAlternatingChain M [p, q, z, j] := by
  have hp_mem : p ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hp, hqp⟩
  have hj_mem : j ∈ pendantNeighbors D z := mem_pendantNeighbors_iff.mpr ⟨hj, hzj⟩
  have hq_np : IsNonPendant D q := fun hq ↦
    hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hq hp hqp
  have hz_np : IsNonPendant D z := fun hz ↦
    hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hz hj hzj
  have hp_ne_z : p ≠ z := fun h ↦ hz_np (h ▸ hp)
  have hj_ne_q : j ≠ q := fun h ↦ hq_np (h ▸ hj)
  have hp_ne_j : p ≠ j := fun h ↦
    hqz (hp.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric hqp) (h ▸ hD.isSymmetric hzj))
  have hL_cyc : IsCycleChain D p j [p, q, z, j] := by
    refine ⟨by simp, ?_, rfl, rfl, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, not_or, or_false, and_true]
      exact ⟨⟨hD.isSimpleSymmetric.ne_of_adj (hD.isSymmetric hqp), hp_ne_z, hp_ne_j⟩,
        ⟨hqz, hj_ne_q.symm⟩, hD.isSimpleSymmetric.ne_of_adj hzj⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hqp),
        hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hadj,
        hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hzj⟩
  obtain ⟨M0, hM0⟩ := maxMatchings_nonempty D
  obtain ⟨f0, ⟨hf0_mem, _⟩, _⟩ :=
    hD.existsUnique_choice_of_isMaximumMatching hconn hcard (mem_maxMatchings_iff.mp hM0)
  let Q := nonPendantFinset D
  let g0 : ∀ r ∈ Q, V := fun r hr ↦ if r = q then p else if r = z then j else f0 r hr
  have hg0_mem : ∀ r (hr : r ∈ Q), g0 r hr ∈ pendantNeighbors D r := by
    intro r hr; dsimp only [g0]
    split_ifs with hrq hrz
    · subst hrq; exact hp_mem
    · subst hrz; exact hj_mem
    · exact hf0_mem r hr
  have hM_g0 := mem_maxMatchings_iff.mpr
    (hD.isMaximumMatching_matchingOfChoice hconn hcard g0 hg0_mem)
  have hqz_notM : s(q, z) ∉ matchingOfChoice D g0 := fun hmem ↦
    hD.not_mem_of_isNonPendantCycle (mem_maxMatchings_iff.mp hM_g0)
      (isNonPendantCycle_mk_iff.mpr
        ⟨hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hadj, hq_np, hz_np⟩) hmem
  have hs1 : s(p, q) ∈ matchingOfChoice D g0 := by
    rw [Sym2.eq_swap, mem_matchingOfChoice_iff]
    exact ⟨q, mem_nonPendantFinset_iff.mpr hq_np, by simp [g0]⟩
  have hs2 : s(z, j) ∈ matchingOfChoice D g0 := by
    rw [mem_matchingOfChoice_iff]
    exact ⟨z, mem_nonPendantFinset_iff.mpr hz_np, by simp [g0, hqz.symm]⟩
  exact ⟨hL_cyc, matchingOfChoice D g0, hM_g0,
    isAlternatingChain_four_iff.mpr ⟨hs1, hqz_notM, hs2⟩⟩

/-- Classification of maximally matchable pairs `(p, j)` between pendant vertices in
`D ∈ \mathcal{D}` with `D.IsStronglyConnected` and `3 ≤ Fintype.card V`. -/
theorem IsClassD.altChain_pendant_pendant_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsClassD D) (hconn : D.IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {p q j : V} (hp : IsPendant D p) (hqp : D.Adj q p) (hj : IsPendant D j) :
    IsMaximallyMatchable D p j ↔
      ∃ z : V, IsNonPendant D z ∧ q ≠ z ∧ D.Adj q z ∧ D.Adj z j := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨hMmax_mem, L, hL, halt⟩ := mem_matchingChainMatchings_iff.mp hM
    have hMmax : IsMaximumMatching D M := mem_maxMatchings_iff.mp hMmax_mem
    rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax hL halt with h2 | h4
    · exfalso
      match L with
      | [a, b] =>
        have ha : a = p := by simpa using hL.2.2.1
        have hb : b = j := by simpa using hL.2.2.2.1
        have hpj : D.Adj p j := by
          rw [← ha, ← hb]
          exact ((List.isChain_cons_cons.mp hL.2.2.2.2).1).adj
        exact hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hp hj hpj
      | [] | [_] | _ :: _ :: _ :: _ => simp at h2
    · match L with
      | [a, q', z, b] =>
        have ha : a = p := by simpa using hL.2.2.1
        have hb : b = j := by simpa using hL.2.2.2.1
        have hnd := hL.2.1
        have hch := hL.2.2.2.2
        have hq' : q' = q := hp.eq_of_isTwoCycle
          (by rw [← ha]; exact (List.isChain_cons_cons.mp hch).1)
          (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr (hD.isSymmetric hqp))
        have hqz : D.Adj q z := by
          rw [← hq']
          exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1.adj
        have hzj : D.Adj z j := by
          rw [← hb]
          exact (List.isChain_cons_cons.mp
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1.adj
        have hq_ne_z : q ≠ z := by
          rw [← hq']
          exact fun h ↦ (List.nodup_cons.mp hnd.of_cons).1 (by simp [h])
        have hz_np : IsNonPendant D z := fun hz ↦
          hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hz hj hzj
        exact ⟨z, hz_np, hq_ne_z, hqz, hzj⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h4
  · rintro ⟨z, _, hqz, hqz_adj, hzj⟩
    obtain ⟨hL_cyc, M, hM, halt⟩ :=
      hD.isMaximallyMatchable_pendant_four hconn hcard hp hqp hj hzj hqz hqz_adj
    exact ⟨M, mem_matchingChainMatchings_iff.mpr ⟨hM, [p, q, z, j], hL_cyc, halt⟩⟩

/-- Formula for `muEntry A p j` when `p` is a pendant neighbor of `q` and `j` is a pendant
neighbor of an adjacent non-pendant `z ≠ q`. -/
theorem IsClassD.muEntry_pendant_pendant_adj [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hcard : 3 ≤ Fintype.card V)
    {p q z j : V} (hp : IsPendant (matrixDigraph A) p) (hqp : (matrixDigraph A).Adj q p)
    (hj : IsPendant (matrixDigraph A) j) (hzj : (matrixDigraph A).Adj z j)
    (hqz : q ≠ z) (hadj : (matrixDigraph A).Adj q z) :
    muEntry A p j =
      -(A p q * A q z * A z j) *
        ∑ M ∈ matchingChainMatchings (matrixDigraph A) p j, betaBar A p j M := by
  classical
  obtain ⟨hL_cyc, M, hM, halt_M⟩ :=
    hD.isMaximallyMatchable_pendant_four hconn hcard hp hqp hj hzj hqz hadj
  have hmm : IsMaximallyMatchable (matrixDigraph A) p j :=
    ⟨M, mem_matchingChainMatchings_iff.mpr ⟨hM, [p, q, z, j], hL_cyc, halt_M⟩⟩
  have halt : altChain (matrixDigraph A) p j = [p, q, z, j] :=
    hD.altChain_eq_of_isAlternatingChain hM hL_cyc halt_M
  rw [muEntry_def, betaEntry_of_isMaximallyMatchable hmm]
  simp only [halt, List.length_cons, List.length_nil, Nat.reduceAdd,
    show (4 - 2) / 2 = 1 from rfl, pow_one, chainPathProd_cons_cons,
    chainPathProd_singleton, mul_one]
  ring

private lemma chainPathProd_transpose_reverse [CommMonoid R] (A : Matrix V V R) (L : List V) :
    chainPathProd A.transpose L.reverse = chainPathProd A L := by
  have hcons_app : ∀ (y x : V) (ys : List V),
      chainPathProd A.transpose ((y :: ys) ++ [x]) =
        chainPathProd A.transpose (y :: ys) *
          A x ((y :: ys).getLast (List.cons_ne_nil _ _)) := by
    intro y x ys
    induction ys generalizing y with
    | nil => simp [Matrix.transpose_apply]
    | cons z zs ih =>
      change chainPathProd A.transpose (y :: (z :: (zs ++ [x]))) = _
      rw [chainPathProd_cons_cons]
      have h := ih z
      simp only [List.cons_append] at h
      rw [h, List.getLast_cons (List.cons_ne_nil z zs), ← mul_assoc]
      rfl
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [List.reverse_cons, chainPathProd_cons_cons]
      have hne : (b :: t').reverse ≠ [] := by simp
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      have hlast? : (y :: ys).getLast? = some b := by
        rw [← hy, List.getLast?_reverse]; rfl
      have hlast : (y :: ys).getLast (List.cons_ne_nil _ _) = b := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)] at hlast?
        exact Option.some.inj hlast?
      have hL : (b :: t').reverse ++ [a] = (y :: ys) ++ [a] := by rw [hy]
      rw [hL, hcons_app, hlast, ← hy, ih, mul_comm]

/-- For a simple symmetric digraph `D(A)`, the digraph of `Aᵀ` equals `D(A)`. -/
theorem IsSimpleSymmetric.matrixDigraph_transpose [Zero R] {A : Matrix V V R}
    (hD : IsSimpleSymmetric (matrixDigraph A)) :
    matrixDigraph A.transpose = matrixDigraph A := by
  rw [Papers.arxiv_2312_08691.matrixDigraph_transpose]
  ext u v
  exact hD.adj_comm v u

/-- Transposing a matrix in class $\mathcal{D}$ transposes `muEntry`. -/
theorem IsClassD.muEntry_transpose [Fintype V] [DecidableEq V] [CommRing R] {A : Matrix V V R}
    (hD : IsClassD (matrixDigraph A)) (i j : V) :
    muEntry A.transpose j i = muEntry A i j := by
  have hDt : matrixDigraph A.transpose = matrixDigraph A :=
    hD.isSimpleSymmetric.matrixDigraph_transpose
  rw [muEntry_def, muEntry_def, hDt, matchingChainMatchings_comm]
  by_cases hm : IsMaximallyMatchable (matrixDigraph A) i j
  · have hmj : IsMaximallyMatchable (matrixDigraph A) j i :=
      (isMaximallyMatchable_comm _ _ _).mp hm
    have hrev := hD.altChain_reverse hm
    have hlen : (altChain (matrixDigraph A) j i).length =
        (altChain (matrixDigraph A) i j).length := by
      rw [hrev, List.length_reverse]
    have hpath : chainPathProd A.transpose (altChain (matrixDigraph A) j i) =
        chainPathProd A (altChain (matrixDigraph A) i j) := by
      rw [hrev, chainPathProd_transpose_reverse]
    have hmt : IsMaximallyMatchable (matrixDigraph A.transpose) j i := by
      rwa [hDt]
    have hbeta : betaEntry A.transpose j i = betaEntry A i j := by
      rw [betaEntry_of_isMaximallyMatchable hmt, betaEntry_of_isMaximallyMatchable hm,
        hDt, hlen, hpath]
    rw [hbeta]
    refine congrArg (betaEntry A i j * ·) (Finset.sum_congr rfl fun M _ ↦ ?_)
    rw [betaBar_def, betaBar_def, hDt, hrev, toFinset_chainEdges_reverse]
    simp only [matchingProd_def]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rcases e with ⟨u, v⟩
    simp [sym2CycleProd_mk, Matrix.transpose_apply, mul_comm]
  · have hmj : ¬ IsMaximallyMatchable (matrixDigraph A.transpose) j i := by
      rw [hDt, isMaximallyMatchable_comm]; exact hm
    have hbt : betaEntry A.transpose j i = 0 := betaEntry_of_not_isMaximallyMatchable hmj
    rw [hbt, zero_mul, betaEntry_of_not_isMaximallyMatchable hm, zero_mul]

/-- Transposing a matrix in class $\mathcal{D}$ transposes `graphicalNumeratorMatrix`. -/
theorem IsClassD.graphicalNumeratorMatrix_transpose [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A)) :
    graphicalNumeratorMatrix A.transpose = (graphicalNumeratorMatrix A).transpose := by
  ext i j
  exact hD.muEntry_transpose j i

/-- For a simple symmetric digraph `D(A)`, `deltaMatrix A.transpose = deltaMatrix A`. -/
theorem IsSimpleSymmetric.deltaMatrix_transpose [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsSimpleSymmetric (matrixDigraph A)) :
    deltaMatrix A.transpose = deltaMatrix A := by
  rw [deltaMatrix_def, deltaMatrix_def, hD.matrixDigraph_transpose]
  refine Finset.sum_congr rfl fun M _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rcases e with ⟨u, v⟩
  simp [sym2CycleProd_mk, Matrix.transpose_apply, mul_comm]

end GraphicalNumerator

/-! ### 2. Cardinality-Two Base Case and Matrix Identities -/

section MatrixIdentities

variable {V R : Type*}

/-- When `Fintype.card V = 2` and `D` is strongly connected and simple symmetric, the two vertices
are adjacent and pendant, and `maxMatchings D = {{s(u, v)}}`. -/
theorem IsSimpleSymmetric.card_eq_two_structure [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : IsSimpleSymmetric D) (hconn : D.IsStronglyConnected) (h2 : Fintype.card V = 2) :
    ∀ u v : V, u ≠ v →
      D.Adj u v ∧ IsPendant D u ∧ IsPendant D v ∧ maxMatchings D = {{s(u, v)}} := by
  intro u v huv
  have huniv : (Finset.univ : Finset V) = {u, v} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair huv, Finset.card_univ, h2])).symm
  have hall : ∀ x : V, x = u ∨ x = v := fun x ↦ by
    have hx : x ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ x
    simpa using hx
  have hadj : D.Adj u v := by
    have hreach := hconn u v
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact (huv rfl).elim
    | @head a c hac _ _ =>
      rcases hall c with rfl | rfl
      · exact (hD.ne_of_adj hac rfl).elim
      · exact hac
  have hpu : IsPendant D u := ⟨v, hD.isTwoCycle_mk_iff.mpr hadj, fun k hk ↦ by
    rcases hall k with rfl | rfl
    · exact (hk.ne rfl).elim
    · rfl⟩
  have hpv : IsPendant D v := ⟨u, hD.isTwoCycle_mk_iff.mpr (hD.adj_symm hadj), fun k hk ↦ by
    rcases hall k with rfl | rfl
    · rfl
    · exact (hk.ne rfl).elim⟩
  have hsub_pair : ∀ {M : Finset (Sym2 V)}, IsCycleMatching D M → M ⊆ {s(u, v)} := by
    intro M hM e he
    rcases e with ⟨a, b⟩
    have hne := (hM.isTwoCycle he).ne
    rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
    · exact (hne rfl).elim
    · simp
    · simp [Sym2.eq_swap]
    · exact (hne rfl).elim
  have hmax : maxMatchings D = {{s(u, v)}} := by
    ext M
    rw [mem_maxMatchings_iff, Finset.mem_singleton]
    refine ⟨fun hM ↦ Finset.eq_of_subset_of_card_le (hsub_pair hM.1) (by
      simpa using hM.2 {s(u, v)}
        (isCycleMatching_singleton_iff.mpr (hD.isTwoCycle_mk_iff.mpr hadj))), ?_⟩
    rintro rfl
    exact ⟨isCycleMatching_singleton_iff.mpr (hD.isTwoCycle_mk_iff.mpr hadj),
      fun M' hM' ↦ by simpa using Finset.card_le_card (hsub_pair hM')⟩
  exact ⟨hadj, hpu, hpv, hmax⟩

/-- In the 2-vertex strongly connected case, distinct vertices `u ≠ v` are maximally matchable
with `muEntry A u v = A u v` and `deltaMatrix A = A u v * A v u`. -/
theorem IsSimpleSymmetric.muEntry_card_eq_two [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsSimpleSymmetric (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (h2 : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) :
    IsMaximallyMatchable (matrixDigraph A) u v ∧ muEntry A u v = A u v ∧
      deltaMatrix A = A u v * A v u := by
  classical
  obtain ⟨hadj, _, _, hmax⟩ := hD.card_eq_two_structure hconn h2 u v huv
  have hmem_max : {s(u, v)} ∈ maxMatchings (matrixDigraph A) := by
    rw [hmax]; exact Finset.mem_singleton_self _
  have hmm : IsMaximallyMatchable (matrixDigraph A) u v :=
    ⟨{s(u, v)}, mem_matchingChainMatchings_iff.mpr ⟨hmem_max, [u, v],
      isCycleChain_pair_iff.mpr (hD.isTwoCycle_mk_iff.mpr hadj),
      isAlternatingChain_pair_iff.mpr (Finset.mem_singleton_self _)⟩⟩
  have halt : altChain (matrixDigraph A) u v = [u, v] := by
    obtain ⟨hL', _, _, _⟩ := isCycleChain_altChain hmm
    match hL_eq : altChain (matrixDigraph A) u v with
    | [] | [_] => simp [hL_eq] at hL'
    | [a, b] =>
      have ha : a = u := by simpa [hL_eq] using hL'.2.2.1
      have hb : b = v := by simpa [hL_eq] using hL'.2.2.2.1
      simp [ha, hb]
    | a :: b :: c :: t =>
      exfalso
      have hnd := hL'.2.1
      rw [hL_eq] at hnd
      have huniv : (Finset.univ : Finset V) = {u, v} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_pair huv, Finset.card_univ, h2])).symm
      have hall : ∀ x : V, x = u ∨ x = v := fun x ↦ by
        have hx : x ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ x
        simpa using hx
      have hle3 : (a :: b :: c :: t).length ≤ 2 := by
        have : (a :: b :: c :: t).toFinset ⊆ ({u, v} : Finset V) := by
          intro x _; rcases hall x with rfl | rfl <;> simp
        calc (a :: b :: c :: t).length = (a :: b :: c :: t).toFinset.card :=
              (List.toFinset_card_of_nodup hnd).symm
          _ ≤ ({u, v} : Finset V).card := Finset.card_le_card this
          _ ≤ 2 := Finset.card_le_two
      simp at hle3
  have hchain : matchingChainMatchings (matrixDigraph A) u v = {{s(u, v)}} := by
    ext M
    rw [mem_matchingChainMatchings_iff, hmax, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, [u, v],
      isCycleChain_pair_iff.mpr (hD.isTwoCycle_mk_iff.mpr hadj),
      isAlternatingChain_pair_iff.mpr (h ▸ Finset.mem_singleton_self _)⟩⟩
  have hmu_eq : muEntry A u v = A u v := by
    rw [muEntry_def, betaEntry_of_isMaximallyMatchable hmm]
    simp only [halt, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.sub_self, Nat.zero_div, pow_zero, one_mul, chainPathProd_pair, hchain,
      Finset.sum_singleton, betaBar_def, chainEdges_pair, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.sdiff_self, matchingProd_empty, mul_one]
  have hdelta_eq : deltaMatrix A = A u v * A v u := by
    rw [deltaMatrix_def, hmax, Finset.sum_singleton, matchingProd_def, Finset.prod_singleton,
      sym2CycleProd_mk]
  exact ⟨hmm, hmu_eq, hdelta_eq⟩

/-- In the 2-vertex strongly connected case, `A * X = Δ_A • 1` and `X * A = Δ_A • 1`. -/
theorem IsSimpleSymmetric.mul_graphicalNumeratorMatrix_of_card_eq_two [Fintype V] [DecidableEq V]
    [CommRing R] {A : Matrix V V R} (hD : IsSimpleSymmetric (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (h2 : Fintype.card V = 2) :
    A * graphicalNumeratorMatrix A = deltaMatrix A • (1 : Matrix V V R) ∧
      graphicalNumeratorMatrix A * A = deltaMatrix A • (1 : Matrix V V R) := by
  classical
  have hdiag : ∀ x : V, A x x = 0 := fun x ↦ by
    by_contra hne; exact hD.isLoopless x hne
  have hother : ∀ i : V, ∃ k : V, k ≠ i := fun i ↦ by
    by_contra hnone; push Not at hnone
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩
    omega
  have hpair : ∀ i : V, ∃ k : V, k ≠ i ∧ (Finset.univ : Finset V) = {i, k} := fun i ↦ by
    obtain ⟨k, hki⟩ := hother i
    exact ⟨k, hki, (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hki.symm, Finset.card_univ, h2])).symm⟩
  have hne_eq : ∀ {i j k : V}, (Finset.univ : Finset V) = {i, k} → i ≠ j → j = k := by
    intro i j k huniv hij
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ j) with rfl | hj'
    · exact (hij rfl).elim
    · exact Finset.mem_singleton.mp hj'
  constructor <;>
  · ext i j
    simp only [Matrix.mul_apply, graphicalNumeratorMatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    obtain ⟨k, hki, huniv⟩ := hpair i
    rw [huniv, Finset.sum_pair hki.symm]
    by_cases hij : i = j
    · subst hij
      first
      | (obtain ⟨_, hmuki, hdelta⟩ := hD.muEntry_card_eq_two hconn h2 hki
         rw [hdiag i, zero_mul, zero_add, hmuki, mul_comm (A i k) (A k i), ← hdelta]; simp)
      | (obtain ⟨_, hmuik, hdelta⟩ := hD.muEntry_card_eq_two hconn h2 hki.symm
         rw [muEntry_self, zero_mul, zero_add, hmuik, ← hdelta]; simp)
    · have hjk := hne_eq huniv hij
      subst hjk
      simp [hij, hdiag]

private lemma mul_matchingProd_pendant [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A)) {q k : V}
    (hk : k ∈ pendantNeighbors (matrixDigraph A) q) :
    (A q k * A k q) *
        ∑ M ∈ matchingChainMatchings (matrixDigraph A) k q, betaBar A k q M =
      ∑ M ∈ matchedMaxMatchings (matrixDigraph A) k, matchingProd A M := by
  have hk' := mem_pendantNeighbors_iff.mp hk
  rw [hD.matchingChainMatchings_pendant_eq hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hM' := mem_matchedMaxMatchings_iff.mp hM
  have hsr : s(q, k) ∈ M := by
    rw [Sym2.eq_swap]
    exact (hD.isSimpleSymmetric.isVertexMatched_pendant_iff_pair_mem
      (mem_maxMatchings_iff.mp hM'.1).1 hk'.1 hk'.2).mp hM'.2
  rw [betaBar_def, hD.altChain_pendant hk hM]
  simp only [chainEdges_pair, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  have hs : A q k * A k q = matchingProd A {s(q, k)} := by
    simp [matchingProd_def, sym2CycleProd_mk]
  rw [Sym2.eq_swap (a := k) (b := q), hs]
  exact matchingProd_sdiff_mul A (Finset.singleton_subset_iff.mpr hsr)

private lemma mul_graphicalNumeratorMatrix_of_card_le_two [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hle2 : Fintype.card V ≤ 2) :
    A * graphicalNumeratorMatrix A = deltaMatrix A • (1 : Matrix V V R) ∧
      graphicalNumeratorMatrix A * A = deltaMatrix A • (1 : Matrix V V R) := by
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  by_cases hc0 : Fintype.card V = 0
  · have he : IsEmpty V := Fintype.card_eq_zero_iff.mp hc0
    exact ⟨Matrix.ext fun i _ ↦ he.elim i, Matrix.ext fun i _ ↦ he.elim i⟩
  · exact hD.isSimpleSymmetric.mul_graphicalNumeratorMatrix_of_card_eq_two hconn (by omega)

/-- Exact entrywise formula for `A * graphicalNumeratorMatrix A` when `D(A) ∈ \mathcal{D}` is
strongly connected over a commutative ring. -/
theorem IsClassD.mul_graphicalNumeratorMatrix_apply [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (i j : V) :
    (A * graphicalNumeratorMatrix A) i j = by
      classical
      exact if i = j then
        if IsNonPendant (matrixDigraph A) i then deltaMatrix A
        else ∑ M ∈ matchedMaxMatchings (matrixDigraph A) i, matchingProd A M
      else
        if hcond : IsPendant (matrixDigraph A) i ∧ IsPendant (matrixDigraph A) j ∧
            ∃ q : V, (matrixDigraph A).Adj i q ∧ (matrixDigraph A).Adj j q then
          A hcond.2.2.choose j * muEntry A i hcond.2.2.choose
        else 0 := by
  classical
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  by_cases hle2 : Fintype.card V ≤ 2
  · have hc2 : Fintype.card V = 2 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
      omega
    have hAX := (hD.isSimpleSymmetric.mul_graphicalNumeratorMatrix_of_card_eq_two hconn hc2).1
    rw [hAX, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hki⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) i
      obtain ⟨_, hpi, _, hmax⟩ :=
        hD.isSimpleSymmetric.card_eq_two_structure hconn hc2 i k hki.symm
      have hni : ¬ IsNonPendant (matrixDigraph A) i := fun h ↦ h hpi
      have hmatch :
          matchedMaxMatchings (matrixDigraph A) i = maxMatchings (matrixDigraph A) := by
        ext M
        simp only [mem_matchedMaxMatchings_iff, hmax, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨s(i, k), h ▸ Finset.mem_singleton_self _,
          Sym2.mem_mk_left i k⟩⟩⟩
      simp only [↓reduceIte, hni, hmatch, ← deltaMatrix_def, mul_one]
    · have huniv : (Finset.univ : Finset V) = {i, j} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_pair hij, Finset.card_univ, hc2])).symm
      have hnot : ¬ (IsPendant (matrixDigraph A) i ∧ IsPendant (matrixDigraph A) j ∧
          ∃ q : V, (matrixDigraph A).Adj i q ∧ (matrixDigraph A).Adj j q) := by
        rintro ⟨_, _, q, hiq, hjq⟩
        have hq_mem : q ∈ ({i, j} : Finset V) := huniv ▸ Finset.mem_univ q
        rcases Finset.mem_insert.mp hq_mem with rfl | hqj
        · exact hD.isLoopless q hiq
        · exact hD.isLoopless q ((Finset.mem_singleton.mp hqj) ▸ hjq)
      simp only [hij, ↓reduceIte, hnot, ↓reduceDIte, mul_zero]
  · have hcard : 3 ≤ Fintype.card V := by omega
    let D := matrixDigraph A
    rw [Matrix.mul_apply]
    have hzero_of_not_adj : ∀ k : V, ¬ D.Adj i k → A i k * muEntry A k j = 0 := by
      intro k hnk
      have hik : A i k = 0 := by by_contra hne; exact hnk hne
      rw [hik, zero_mul]
    by_cases hi : IsPendant D i
    · obtain ⟨q, hqi, hq_uniq⟩ := hi.existsUnique
      have hi_adj_q : D.Adj i q := hqi.adj
      have hq_adj_i : D.Adj q i := hqi.adj_symm
      have hq_np : IsNonPendant D q := fun hq ↦
        hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hi hq hi_adj_q
      have hi_mem : i ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hi, hq_adj_i⟩
      have hsum_q : ∑ k : V, A i k * graphicalNumeratorMatrix A k j = A i q * muEntry A q j := by
        refine Finset.sum_eq_single q ?_ (fun hq_univ ↦ (hq_univ (Finset.mem_univ q)).elim)
        intro k _ hkq
        simpa using hzero_of_not_adj k fun hik ↦
          hkq (hq_uniq k (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hik))
      rw [hsum_q]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        split_ifs with hi_np
        · exact absurd hi hi_np
        · rw [hD.muEntry_neighbor_pendant hi hq_adj_i, ← mul_assoc, mul_comm (A i q) (A q i)]
          exact mul_matchingProd_pendant hD hi_mem
      · simp only [hij, ↓reduceIte]
        by_cases hj : IsPendant D j
        · by_cases hqj : D.Adj j q
          · have hcond : IsPendant D i ∧ IsPendant D j ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj j q' :=
              ⟨hi, hj, q, hi_adj_q, hqj⟩
            split_ifs with hcond'
            · have hq_eq : hcond'.2.2.choose = q :=
                hi.eq_of_adj hD.isSimpleSymmetric hcond'.2.2.choose_spec.1 hi_adj_q
              rw [hq_eq]
              have hj_adj_q : D.Adj q j := hD.isSymmetric hqj
              have hj_mem : j ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hj, hj_adj_q⟩
              rw [hD.muEntry_neighbor_pendant hj hj_adj_q, hD.muEntry_pendant_neighbor hi hq_adj_i,
                hD.sum_betaBar_pendant_eq hconn hj_mem hi_mem]
              ring
            · exact absurd hcond hcond'
          · have hnot : ¬ (IsPendant D i ∧ IsPendant D j ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj j q') := by
              rintro ⟨_, _, q', hiq', hjq'⟩
              exact hqj (hi.eq_of_adj hD.isSimpleSymmetric hiq' hi_adj_q ▸ hjq')
            split_ifs with hcond'
            · exact absurd hcond' hnot
            · obtain ⟨z, hzj, _⟩ := hj.existsUnique
              have hqz : q ≠ z := fun heq ↦ hqj (heq ▸ hzj.adj)
              have hnot_mm : ¬ IsMaximallyMatchable D q j := fun h ↦
                hD.not_isMaximallyMatchable_pendant_nonPendant_ne hj hzj.adj hq_np hqz
                  ((isMaximallyMatchable_comm D j q).mp h)
              rw [muEntry_of_not_isMaximallyMatchable hnot_mm, mul_zero]
        · have hnot : ¬ (IsPendant D i ∧ IsPendant D j ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj j q') :=
            fun h ↦ hj h.2.1
          split_ifs with hcond'
          · exact absurd hcond' hnot
          · rw [hD.muEntry_of_isNonPendant hq_np (show IsNonPendant D j from hj), mul_zero]
    · have hi_np : IsNonPendant D i := hi
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        split_ifs with hi_np'
        · have hne_zero : ∀ k ∈ Finset.univ, k ∉ pendantNeighbors D i →
              A i k * graphicalNumeratorMatrix A k i = 0 := by
            intro k _ hkn
            rw [graphicalNumeratorMatrix_apply]
            by_cases hik : D.Adj i k
            · exact (mul_eq_zero_of_right _ (hD.muEntry_of_isNonPendant
                (fun hk ↦ hkn (mem_pendantNeighbors_iff.mpr ⟨hk, hik⟩)) hi_np))
            · exact hzero_of_not_adj k hik
          rw [← Finset.sum_subset (Finset.subset_univ (pendantNeighbors D i)) hne_zero]
          obtain ⟨p₀, hp₀⟩ := hD.pendantNeighbors_nonempty hi_np
          have hterm : ∀ k ∈ pendantNeighbors D i,
              A i k * graphicalNumeratorMatrix A k i =
                (A i k * A k i) * ∑ M ∈ matchingChainMatchings D p₀ i, betaBar A p₀ i M := by
            intro k hk
            have hk' := mem_pendantNeighbors_iff.mp hk
            rw [graphicalNumeratorMatrix_apply, hD.muEntry_pendant_neighbor hk'.1 hk'.2,
              hD.sum_betaBar_pendant_eq hconn hk hp₀, mul_assoc]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← alphaCoeff_def]
          exact (hD.deltaMatrix_eq_alphaCoeff_mul_sum_betaBar hconn hp₀).symm
        · exact absurd hi_np hi_np'
      · simp only [hij, ↓reduceIte]
        have hnot : ¬ (IsPendant D i ∧ IsPendant D j ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj j q') :=
          fun h ↦ hi h.1
        split_ifs with hcond'
        · exact absurd hcond' hnot
        · by_cases hj : IsPendant D j
          · obtain ⟨z, hzj, _⟩ := hj.existsUnique
            have hj_adj_z : D.Adj j z := hzj.adj
            have hz_adj_j : D.Adj z j := hzj.adj_symm
            have hz_np : IsNonPendant D z := fun hz ↦
              hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hj hz hj_adj_z
            have hj_mem : j ∈ pendantNeighbors D z := mem_pendantNeighbors_iff.mpr ⟨hj, hz_adj_j⟩
            by_cases hiz : i = z
            · subst hiz
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [graphicalNumeratorMatrix_apply]
              by_cases hk : IsPendant D k
              · by_cases hik : D.Adj i k
                · have hk_not_mm : ¬ IsMaximallyMatchable D k j := by
                    intro hmm
                    obtain ⟨z', _, hiz', _, hz'j⟩ :=
                      (hD.altChain_pendant_pendant_iff hconn hcard hk hik hj).mp hmm
                    exact hiz'
                      (hj.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric hz'j) hj_adj_z).symm
                  rw [muEntry_of_not_isMaximallyMatchable hk_not_mm, mul_zero]
                · exact hzero_of_not_adj k hik
              · by_cases hki : k = i
                · subst hki
                  have hii : A k k = 0 := by
                    by_contra hne; exact hD.isSimpleSymmetric.isLoopless k hne
                  rw [hii, zero_mul]
                · rw [muEntry_of_not_isMaximallyMatchable
                    (fun h ↦ hD.not_isMaximallyMatchable_pendant_nonPendant_ne hj hj_adj_z hk hki
                      ((isMaximallyMatchable_comm D j k).mp h)),
                    mul_zero]
            · by_cases hadj_iz : D.Adj i z
              · have hsplit : ∑ k : V, A i k * graphicalNumeratorMatrix A k j =
                    A i z * muEntry A z j + ∑ k ∈ pendantNeighbors D i, A i k * muEntry A k j := by
                  have hsub : insert z (pendantNeighbors D i) ⊆ Finset.univ := Finset.subset_univ _
                  have hzn : z ∉ pendantNeighbors D i := fun h ↦
                    hz_np (mem_pendantNeighbors_iff.mp h).1
                  rw [← Finset.sum_subset hsub ?_, Finset.sum_insert hzn]
                  · rfl
                  · intro k _ hkn
                    rw [Finset.mem_insert, not_or] at hkn
                    rw [graphicalNumeratorMatrix_apply]
                    by_cases hk : IsPendant D k
                    · exact hzero_of_not_adj k fun hik ↦
                        hkn.2 (mem_pendantNeighbors_iff.mpr ⟨hk, hik⟩)
                    · rw [muEntry_of_not_isMaximallyMatchable
                        (fun h ↦ hD.not_isMaximallyMatchable_pendant_nonPendant_ne hj hj_adj_z hk
                          hkn.1 ((isMaximallyMatchable_comm D j k).mp h)),
                        mul_zero]
                rw [hsplit]
                have hiQ : i ∈ nonPendantFinset D := mem_nonPendantFinset_iff.mpr hi_np
                have hz_term : A i z * muEntry A z j =
                    A i z * A z j * alphaCoeff A i *
                      ∏ r ∈ ((nonPendantFinset D).erase i).erase z, alphaCoeff A r := by
                  rw [hD.muEntry_neighbor_pendant hj hz_adj_j,
                    hD.sum_betaBar_pendant_eq_prod_erase hconn hcard hz_np hj_mem]
                  have hi_in : i ∈ (nonPendantFinset D).erase z := Finset.mem_erase.mpr ⟨hiz, hiQ⟩
                  rw [← Finset.mul_prod_erase ((nonPendantFinset D).erase z)
                    (fun r ↦ alphaCoeff A r) hi_in, Finset.erase_right_comm]
                  ring
                have hp_sum : ∑ k ∈ pendantNeighbors D i, A i k * muEntry A k j =
                    -(A i z * A z j * alphaCoeff A i *
                      ∏ r ∈ ((nonPendantFinset D).erase i).erase z, alphaCoeff A r) := by
                  have hterm : ∀ k ∈ pendantNeighbors D i,
                      A i k * muEntry A k j =
                        -(A i k * A k i) * (A i z * A z j *
                          ∏ r ∈ ((nonPendantFinset D).erase i).erase z, alphaCoeff A r) := by
                    intro k hk
                    have hk' := mem_pendantNeighbors_iff.mp hk
                    rw [hD.muEntry_pendant_pendant_adj hconn hcard hk'.1 hk'.2 hj hz_adj_j
                        hiz hadj_iz,
                      hD.sum_betaBar_length_three_eq_prod_erase_erase hconn hcard hi_np hz_np hiz
                        hadj_iz hk hj_mem]
                    ring
                  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_neg_distrib,
                    ← alphaCoeff_def]
                  ring
                rw [hz_term, hp_sum, add_neg_cancel]
              · refine Finset.sum_eq_zero fun k _ ↦ ?_
                rw [graphicalNumeratorMatrix_apply]
                by_cases hk : IsPendant D k
                · by_cases hik : D.Adj i k
                  · have hk_not_mm : ¬ IsMaximallyMatchable D k j := by
                      intro hmm
                      obtain ⟨z', _, _, hiz', hz'j⟩ :=
                        (hD.altChain_pendant_pendant_iff hconn hcard hk hik hj).mp hmm
                      exact hadj_iz (hj.eq_of_adj hD.isSimpleSymmetric
                        (hD.isSymmetric hz'j) hj_adj_z ▸ hiz')
                    rw [muEntry_of_not_isMaximallyMatchable hk_not_mm, mul_zero]
                  · exact hzero_of_not_adj k hik
                · by_cases hkz : k = z
                  · subst hkz; exact hzero_of_not_adj k hadj_iz
                  · rw [muEntry_of_not_isMaximallyMatchable
                      (fun h ↦ hD.not_isMaximallyMatchable_pendant_nonPendant_ne hj hj_adj_z hk hkz
                        ((isMaximallyMatchable_comm D j k).mp h)),
                      mul_zero]
          · refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [graphicalNumeratorMatrix_apply]
            by_cases hk : IsPendant D k
            · by_cases hik : D.Adj i k
              · rw [muEntry_of_not_isMaximallyMatchable
                  (hD.not_isMaximallyMatchable_pendant_nonPendant_ne hk (hD.isSymmetric hik) hj
                    (Ne.symm hij)),
                  mul_zero]
              · exact hzero_of_not_adj k hik
            · rw [hD.muEntry_of_isNonPendant hk hj, mul_zero]

/-- For `i ≠ j` in a strongly connected digraph `D(A) ∈ \mathcal{D}`,
`(A * graphicalNumeratorMatrix A) i j ≠ 0` only when `i` and `j` are pendant vertices with a
common neighbor. -/
theorem IsClassD.mul_graphicalNumeratorMatrix_ne_zero_only_pendant_common_neighbor
    [Fintype V] [DecidableEq V] [CommRing R] {A : Matrix V V R}
    (hD : IsClassD (matrixDigraph A)) (hconn : (matrixDigraph A).IsStronglyConnected)
    {i j : V} (hij : i ≠ j) (hne : (A * graphicalNumeratorMatrix A) i j ≠ 0) :
    IsPendant (matrixDigraph A) i ∧ IsPendant (matrixDigraph A) j ∧
      ∃ q : V, (matrixDigraph A).Adj i q ∧ (matrixDigraph A).Adj j q := by
  rw [hD.mul_graphicalNumeratorMatrix_apply hconn] at hne
  simp only [hij, ↓reduceIte] at hne
  split_ifs at hne with hcond
  · exact hcond
  · exact (hne rfl).elim

/-- Over any commutative ring `R`, if `D(A) ∈ \mathcal{D}` is strongly connected, then
`A * graphicalNumeratorMatrix A = graphicalNumeratorMatrix A * A`. -/
theorem IsClassD.mul_graphicalNumeratorMatrix_comm [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) :
    A * graphicalNumeratorMatrix A = graphicalNumeratorMatrix A * A := by
  classical
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  by_cases hle2 : Fintype.card V ≤ 2
  · obtain ⟨hAX, hXA⟩ := mul_graphicalNumeratorMatrix_of_card_le_two hD hconn hle2
    rw [hAX, hXA]
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hAtD : IsClassD (matrixDigraph A.transpose) := by
      rwa [hD.isSimpleSymmetric.matrixDigraph_transpose]
    have hAtconn : (matrixDigraph A.transpose).IsStronglyConnected := by
      rwa [hD.isSimpleSymmetric.matrixDigraph_transpose]
    have hcommT : (graphicalNumeratorMatrix A * A).transpose =
        A.transpose * graphicalNumeratorMatrix A.transpose := by
      rw [Matrix.transpose_mul, hD.graphicalNumeratorMatrix_transpose]
    ext i j
    have hAt_entry := hAtD.mul_graphicalNumeratorMatrix_apply hAtconn j i
    have hA_entry := hD.mul_graphicalNumeratorMatrix_apply hconn i j
    have hXA_entry : (graphicalNumeratorMatrix A * A) i j =
        (A.transpose * graphicalNumeratorMatrix A.transpose) j i := by
      rw [← hcommT, Matrix.transpose_apply]
    rw [hXA_entry, hAt_entry, hA_entry]
    simp only [hD.isSimpleSymmetric.matrixDigraph_transpose,
      hD.isSimpleSymmetric.deltaMatrix_transpose]
    by_cases hij : i = j
    · subst hij
      have hmp : ∀ M : Finset (Sym2 V), matchingProd A.transpose M = matchingProd A M := fun M ↦ by
        simp only [matchingProd_def]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rcases e with ⟨u, v⟩
        simp [sym2CycleProd_mk, Matrix.transpose_apply, mul_comm]
      simp [hmp]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases hcond : IsPendant (matrixDigraph A) i ∧ IsPendant (matrixDigraph A) j ∧
          ∃ q : V, (matrixDigraph A).Adj i q ∧ (matrixDigraph A).Adj j q
      · have hcond' : IsPendant (matrixDigraph A) j ∧ IsPendant (matrixDigraph A) i ∧
            ∃ q : V, (matrixDigraph A).Adj j q ∧ (matrixDigraph A).Adj i q :=
          ⟨hcond.2.1, hcond.1, hcond.2.2.choose, hcond.2.2.choose_spec.2,
            hcond.2.2.choose_spec.1⟩
        simp only [hcond, hcond', and_self, ↓reduceDIte]
        have hqeq : hcond'.2.2.choose = hcond.2.2.choose :=
          hcond.1.eq_of_adj hD.isSimpleSymmetric hcond'.2.2.choose_spec.2 hcond.2.2.choose_spec.1
        change A hcond.2.2.choose j * muEntry A i hcond.2.2.choose =
          A.transpose hcond'.2.2.choose i * muEntry A.transpose j hcond'.2.2.choose
        rw [hqeq, Matrix.transpose_apply, hD.muEntry_transpose]
        have hqi : (matrixDigraph A).Adj hcond.2.2.choose i :=
          hD.isSymmetric hcond.2.2.choose_spec.1
        have hqj : (matrixDigraph A).Adj hcond.2.2.choose j :=
          hD.isSymmetric hcond.2.2.choose_spec.2
        have hi_mem : i ∈ pendantNeighbors (matrixDigraph A) hcond.2.2.choose :=
          mem_pendantNeighbors_iff.mpr ⟨hcond.1, hqi⟩
        have hj_mem : j ∈ pendantNeighbors (matrixDigraph A) hcond.2.2.choose :=
          mem_pendantNeighbors_iff.mpr ⟨hcond.2.1, hqj⟩
        rw [hD.muEntry_neighbor_pendant hcond.2.1 hqj, hD.muEntry_pendant_neighbor hcond.1 hqi,
          hD.sum_betaBar_pendant_eq hconn hj_mem hi_mem]
        ring
      · have hcond' : ¬ (IsPendant (matrixDigraph A) j ∧ IsPendant (matrixDigraph A) i ∧
            ∃ q : V, (matrixDigraph A).Adj j q ∧ (matrixDigraph A).Adj i q) := fun h ↦
          hcond ⟨h.2.1, h.1, h.2.2.choose, h.2.2.choose_spec.2, h.2.2.choose_spec.1⟩
        simp only [hcond, hcond', ↓reduceDIte]

private lemma sum_pendant_AX_mul [Fintype V] [DecidableEq V] [CommRing R] {A : Matrix V V R}
    (hD : IsClassD (matrixDigraph A)) (hconn : (matrixDigraph A).IsStronglyConnected)
    (hcard : 3 ≤ Fintype.card V) {i q : V} (hi : IsPendant (matrixDigraph A) i)
    (hqi : (matrixDigraph A).Adj q i) (f : V → R)
    (hf : ∀ k ∈ pendantNeighbors (matrixDigraph A) q,
      (A * graphicalNumeratorMatrix A) i k * f k =
        f i * ∑ M ∈ matchedMaxMatchings (matrixDigraph A) k, matchingProd A M) :
    ∑ k : V, (A * graphicalNumeratorMatrix A) i k * f k = deltaMatrix A * f i := by
  classical
  let D := matrixDigraph A
  have hi_adj_q : D.Adj i q := hD.isSymmetric hqi
  have hq_np : IsNonPendant D q := fun hq ↦
    hD.isSimpleSymmetric.pendant_not_adj_pendant hconn hcard hi hq hi_adj_q
  have hi_mem : i ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hi, hqi⟩
  have hother : ∀ k ∈ Finset.univ, k ∉ pendantNeighbors D q →
      (A * graphicalNumeratorMatrix A) i k * f k = 0 := by
    intro k _ hkn
    rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
    by_cases hik : i = k
    · subst hik; exact (hkn hi_mem).elim
    · simp only [hik, ↓reduceIte]
      split_ifs with hcond
      · have hqeq : hcond.2.2.choose = q :=
          hi.eq_of_adj hD.isSimpleSymmetric hcond.2.2.choose_spec.1 hi_adj_q
        exact (hkn (mem_pendantNeighbors_iff.mpr
          ⟨hcond.2.1, hD.isSymmetric (hqeq ▸ hcond.2.2.choose_spec.2)⟩)).elim
      · rw [zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (pendantNeighbors D q)) hother,
    Finset.sum_congr rfl hf, ← Finset.mul_sum, ← Finset.sum_biUnion,
    hD.matchedMaxMatchings_pendant_biUnion hconn (hD.pendantNeighbors_nonempty hq_np),
    ← deltaMatrix_def, mul_comm]
  intro r₁ hr₁ r₂ hr₂ hne
  exact hD.isSimpleSymmetric.disjoint_matchedMaxMatchings_of_ne hr₁ hr₂ hne

/-- Over any commutative ring `R`, if `D(A) ∈ \mathcal{D}` is strongly connected, then
`A * graphicalNumeratorMatrix A * A = deltaMatrix A • A`. -/
theorem IsClassD.mul_graphicalNumeratorMatrix_mul [Fintype V] [DecidableEq V] [CommRing R]
    {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) :
    A * graphicalNumeratorMatrix A * A = deltaMatrix A • A := by
  classical
  by_cases hle2 : Fintype.card V ≤ 2
  · rw [(mul_graphicalNumeratorMatrix_of_card_le_two hD hconn hle2).1, Matrix.smul_mul,
      Matrix.one_mul]
  · have h3 : 3 ≤ Fintype.card V := by omega
    let D := matrixDigraph A
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hi : IsPendant D i
    · obtain ⟨q, hqi, hq_uniq⟩ := hi.existsUnique
      have hi_adj_q : D.Adj i q := hqi.adj
      have hq_adj_i : D.Adj q i := hqi.adj_symm
      have hi_mem : i ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hi, hq_adj_i⟩
      by_cases hjq : j = q
      · subst hjq
        refine sum_pendant_AX_mul hD hconn h3 hi hq_adj_i (A · j) fun k hk ↦ ?_
        have hk' := mem_pendantNeighbors_iff.mp hk
        rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte]
          split_ifs with hi_np
          · exact absurd hi hi_np
          · rw [mul_comm]
        · have hcond : IsPendant D i ∧ IsPendant D k ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj k q' :=
            ⟨hi, hk'.1, j, hi_adj_q, hD.isSymmetric hk'.2⟩
          simp only [hik, ↓reduceIte]
          split_ifs with hcond'
          · have hqeq : hcond'.2.2.choose = j :=
              hi.eq_of_adj hD.isSimpleSymmetric hcond'.2.2.choose_spec.1 hi_adj_q
            rw [hqeq, hD.muEntry_pendant_neighbor hi hq_adj_i,
              hD.sum_betaBar_pendant_eq hconn hi_mem hk]
            have hrw : A j k * (A i j *
                  ∑ M ∈ matchingChainMatchings D k j, betaBar A k j M) * A k j =
                A i j * ((A j k * A k j) *
                  ∑ M ∈ matchingChainMatchings D k j, betaBar A k j M) := by ring
            rw [hrw, mul_matchingProd_pendant hD hk]
          · exact absurd hcond hcond'
      · have hij_zero : A i j = 0 := by
          by_contra hne
          exact hjq (hq_uniq j (hD.isSimpleSymmetric.isTwoCycle_mk_iff.mpr hne))
        rw [hij_zero, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
        by_cases hik : i = k
        · subst hik; simp [hij_zero]
        · simp only [hik, ↓reduceIte]
          split_ifs with hcond
          · have hqeq : hcond.2.2.choose = q :=
              hi.eq_of_adj hD.isSimpleSymmetric hcond.2.2.choose_spec.1 hi_adj_q
            have hkj_zero : A k j = 0 := by
              by_contra hne
              exact hjq (hcond.2.1.eq_of_adj hD.isSimpleSymmetric hne
                (hqeq ▸ hcond.2.2.choose_spec.2))
            rw [hkj_zero, mul_zero]
          · rw [zero_mul]
    · have hi_np : IsNonPendant D i := hi
      have hterm : ∀ k ∈ Finset.univ, k ≠ i →
          (A * graphicalNumeratorMatrix A) i k * A k j = 0 := by
        intro k _ hki
        rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
        have hik : i ≠ k := Ne.symm hki
        have hnot : ¬ (IsPendant D i ∧ IsPendant D k ∧ ∃ q : V, D.Adj i q ∧ D.Adj k q) :=
          fun h ↦ hi_np h.1
        simp only [hik, ↓reduceIte]
        split_ifs with hcond
        · exact absurd hcond hnot
        · rw [zero_mul]
      rw [Finset.sum_eq_single i hterm (fun hi_univ ↦ (hi_univ (Finset.mem_univ i)).elim),
        hD.mul_graphicalNumeratorMatrix_apply hconn i i]
      simp only [↓reduceIte]
      split_ifs with hi_np'
      · rfl
      · exact absurd hi_np hi_np'

/-- Over any commutative ring `R`, if `D(A) ∈ \mathcal{D}` is strongly connected, then
`graphicalNumeratorMatrix A * A * graphicalNumeratorMatrix A =
  deltaMatrix A • graphicalNumeratorMatrix A`. -/
theorem IsClassD.graphicalNumeratorMatrix_mul_graphicalNumeratorMatrix [Fintype V] [DecidableEq V]
    [CommRing R] {A : Matrix V V R} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) :
    graphicalNumeratorMatrix A * A * graphicalNumeratorMatrix A =
      deltaMatrix A • graphicalNumeratorMatrix A := by
  classical
  by_cases hle2 : Fintype.card V ≤ 2
  · rw [(mul_graphicalNumeratorMatrix_of_card_le_two hD hconn hle2).2, Matrix.smul_mul,
      Matrix.one_mul]
  · have h3 : 3 ≤ Fintype.card V := by omega
    rw [← hD.mul_graphicalNumeratorMatrix_comm hconn, Matrix.mul_assoc]
    let D := matrixDigraph A
    ext i j
    have hmul_eq : (A * (graphicalNumeratorMatrix A * graphicalNumeratorMatrix A)) i j =
        ∑ k : V, (A * graphicalNumeratorMatrix A) i k * graphicalNumeratorMatrix A k j := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
    rw [hmul_eq, Matrix.smul_apply, smul_eq_mul, graphicalNumeratorMatrix_apply]
    by_cases hi : IsPendant D i
    · obtain ⟨q, hqi, _⟩ := hi.existsUnique
      have hi_adj_q : D.Adj i q := hqi.adj
      have hq_adj_i : D.Adj q i := hqi.adj_symm
      have hq_np : IsNonPendant D q := fun hq ↦
        hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hi hq hi_adj_q
      have hi_mem : i ∈ pendantNeighbors D q := mem_pendantNeighbors_iff.mpr ⟨hi, hq_adj_i⟩
      by_cases hj : IsPendant D j
      · obtain ⟨z, hzj, _⟩ := hj.existsUnique
        have hj_adj_z : D.Adj j z := hzj.adj
        have hz_adj_j : D.Adj z j := hzj.adj_symm
        have hz_np : IsNonPendant D z := fun hz ↦
          hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hj hz hj_adj_z
        have hj_mem : j ∈ pendantNeighbors D z := mem_pendantNeighbors_iff.mpr ⟨hj, hz_adj_j⟩
        by_cases hmm : IsMaximallyMatchable D i j
        · obtain ⟨z', hz'_np, hqz', hadj_qz', hz'j⟩ :=
            (hD.altChain_pendant_pendant_iff hconn h3 hi hq_adj_i hj).mp hmm
          have hz_eq : z' = z := hj.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric hz'j) hj_adj_z
          subst hz_eq
          refine sum_pendant_AX_mul hD hconn h3 hi hq_adj_i
            (fun k ↦ graphicalNumeratorMatrix A k j) fun k hk ↦ ?_
          have hk' := mem_pendantNeighbors_iff.mp hk
          rw [graphicalNumeratorMatrix_apply, hD.mul_graphicalNumeratorMatrix_apply hconn i k,
            hD.muEntry_pendant_pendant_adj hconn h3 hk'.1 hk'.2 hj hz_adj_j hqz' hadj_qz',
            hD.sum_betaBar_length_three_eq_prod_erase_erase hconn h3 hq_np hz_np hqz' hadj_qz'
              hk hj_mem,
            graphicalNumeratorMatrix_apply,
            hD.muEntry_pendant_pendant_adj hconn h3 hi hq_adj_i hj hz_adj_j hqz' hadj_qz',
            hD.sum_betaBar_length_three_eq_prod_erase_erase hconn h3 hq_np hz_np hqz' hadj_qz'
              hi_mem hj_mem]
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte]
            split_ifs with hi_np
            · exact absurd hi hi_np
            · rw [mul_comm]
          · have hcond : IsPendant D i ∧ IsPendant D k ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj k q' :=
              ⟨hi, hk'.1, q, hi_adj_q, hD.isSymmetric hk'.2⟩
            simp only [hik, ↓reduceIte]
            split_ifs with hcond'
            · have hqeq : hcond'.2.2.choose = q :=
                hi.eq_of_adj hD.isSimpleSymmetric hcond'.2.2.choose_spec.1 hi_adj_q
              rw [hqeq, hD.muEntry_pendant_neighbor hi hq_adj_i,
                hD.sum_betaBar_pendant_eq hconn hi_mem hk]
              have hrw : A q k * (A i q *
                    ∑ M ∈ matchingChainMatchings D k q, betaBar A k q M) *
                    (-(A k q * A q z' * A z' j) *
                      ∏ r ∈ ((nonPendantFinset D).erase q).erase z', alphaCoeff A r) =
                  (-(A i q * A q z' * A z' j) *
                    ∏ r ∈ ((nonPendantFinset D).erase q).erase z', alphaCoeff A r) *
                    ((A q k * A k q) *
                      ∑ M ∈ matchingChainMatchings D k q, betaBar A k q M) := by ring
              rw [hrw, mul_matchingProd_pendant hD hk]
            · exact absurd hcond hcond'
        · rw [muEntry_of_not_isMaximallyMatchable hmm, mul_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
          by_cases hik : i = k
          · subst hik; simp [muEntry_of_not_isMaximallyMatchable hmm]
          · simp only [hik, ↓reduceIte]
            split_ifs with hcond
            · have hk_not_mm : ¬ IsMaximallyMatchable D k j := by
                intro hkj
                have hqeq : hcond.2.2.choose = q :=
                  hi.eq_of_adj hD.isSimpleSymmetric hcond.2.2.choose_spec.1 hi_adj_q
                obtain ⟨z', hz'_np, hqz', hadj_qz', hz'j⟩ :=
                  (hD.altChain_pendant_pendant_iff hconn h3 hcond.2.1
                    (hD.isSymmetric (hqeq ▸ hcond.2.2.choose_spec.2)) hj).mp hkj
                exact hmm ((hD.altChain_pendant_pendant_iff hconn h3 hi hq_adj_i hj).mpr
                  ⟨z', hz'_np, hqz', hadj_qz', hz'j⟩)
              rw [graphicalNumeratorMatrix_apply, muEntry_of_not_isMaximallyMatchable hk_not_mm,
                mul_zero]
            · rw [zero_mul]
      · have hj_np : IsNonPendant D j := hj
        by_cases hjq : j = q
        · subst hjq
          refine sum_pendant_AX_mul hD hconn h3 hi hq_adj_i
            (fun k ↦ graphicalNumeratorMatrix A k j) fun k hk ↦ ?_
          have hk' := mem_pendantNeighbors_iff.mp hk
          rw [graphicalNumeratorMatrix_apply, hD.mul_graphicalNumeratorMatrix_apply hconn i k]
          by_cases hik : i = k
          · subst hik
            simp only [↓reduceIte]
            split_ifs with hi_np
            · exact absurd hi hi_np
            · rw [graphicalNumeratorMatrix_apply, mul_comm]
          · have hcond : IsPendant D i ∧ IsPendant D k ∧ ∃ q' : V, D.Adj i q' ∧ D.Adj k q' :=
              ⟨hi, hk'.1, j, hi_adj_q, hD.isSymmetric hk'.2⟩
            simp only [hik, ↓reduceIte]
            split_ifs with hcond'
            · have hqeq : hcond'.2.2.choose = j :=
                hi.eq_of_adj hD.isSimpleSymmetric hcond'.2.2.choose_spec.1 hi_adj_q
              rw [hqeq, hD.muEntry_pendant_neighbor hk'.1 hk'.2, graphicalNumeratorMatrix_apply,
                hD.muEntry_pendant_neighbor hi hq_adj_i]
              have hrw : A j k * (A i j *
                    ∑ M ∈ matchingChainMatchings D i j, betaBar A i j M) *
                    (A k j * ∑ M ∈ matchingChainMatchings D k j, betaBar A k j M) =
                  (A i j * ∑ M ∈ matchingChainMatchings D i j, betaBar A i j M) *
                    ((A j k * A k j) *
                      ∑ M ∈ matchingChainMatchings D k j, betaBar A k j M) := by ring
              rw [hrw, mul_matchingProd_pendant hD hk]
            · exact absurd hcond hcond'
        · have hnot_mm : ¬ IsMaximallyMatchable D i j :=
            hD.not_isMaximallyMatchable_pendant_nonPendant_ne hi hi_adj_q hj_np hjq
          rw [muEntry_of_not_isMaximallyMatchable hnot_mm, mul_zero]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
          by_cases hik : i = k
          · subst hik; simp [muEntry_of_not_isMaximallyMatchable hnot_mm]
          · simp only [hik, ↓reduceIte]
            split_ifs with hcond
            · have hqeq : hcond.2.2.choose = q :=
                hi.eq_of_adj hD.isSimpleSymmetric hcond.2.2.choose_spec.1 hi_adj_q
              rw [graphicalNumeratorMatrix_apply, muEntry_of_not_isMaximallyMatchable
                (hD.not_isMaximallyMatchable_pendant_nonPendant_ne hcond.2.1
                  (hqeq ▸ hcond.2.2.choose_spec.2) hj_np hjq), mul_zero]
            · rw [zero_mul]
    · have hi_np : IsNonPendant D i := hi
      have hterm : ∀ k ∈ Finset.univ, k ≠ i →
          (A * graphicalNumeratorMatrix A) i k * graphicalNumeratorMatrix A k j = 0 := by
        intro k _ hki
        rw [hD.mul_graphicalNumeratorMatrix_apply hconn i k]
        have hik : i ≠ k := Ne.symm hki
        have hnot : ¬ (IsPendant D i ∧ IsPendant D k ∧ ∃ q : V, D.Adj i q ∧ D.Adj k q) :=
          fun h ↦ hi_np h.1
        simp only [hik, ↓reduceIte]
        split_ifs with hcond
        · exact absurd hcond hnot
        · rw [zero_mul]
      rw [Finset.sum_eq_single i hterm (fun hi_univ ↦ (hi_univ (Finset.mem_univ i)).elim),
        hD.mul_graphicalNumeratorMatrix_apply hconn i i]
      simp only [↓reduceIte]
      split_ifs with hi_np'
      · rfl
      · exact absurd hi_np hi_np'

end MatrixIdentities

/-! ### 3. Group Inverse Existence Criterion, Entry Formula, and Non-Zero Property -/

section FieldGroupInverse

variable {V F : Type*}

/-- Over any field `F`, for a matrix `A` with strongly connected digraph `D(A) ∈ \mathcal{D}`,
the group inverse `A^{\#}` exists if and only if `deltaMatrix A ≠ 0`. -/
theorem IsClassD.isGroupInvertible_iff_deltaMatrix_ne_zero [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) :
    IsGroupInvertible A ↔ deltaMatrix A ≠ 0 := by
  classical
  constructor
  · rintro ⟨X, hX⟩
    have hX' := Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp hX
    rcases hX' with ⟨hAXA, _, hcomm⟩
    have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
    by_cases hle2 : Fintype.card V ≤ 2
    · by_cases hc0 : Fintype.card V = 0
      · have he : IsEmpty V := Fintype.card_eq_zero_iff.mp hc0
        have hd : deltaMatrix A = 1 := by
          rw [deltaMatrix_def]
          have hmax : maxMatchings (matrixDigraph A) = {∅} := by
            ext M
            rw [mem_maxMatchings_iff, Finset.mem_singleton]
            refine ⟨fun _ ↦ Finset.eq_empty_of_forall_notMem fun e _ ↦ ?_,
              fun h ↦ ⟨h ▸ isCycleMatching_empty _, fun M' _ ↦ by
                rw [h, Finset.eq_empty_of_forall_notMem (s := M') fun e _ ↦ ?_]
                rcases e with ⟨u, _⟩; exact he.elim u⟩⟩
            rcases e with ⟨u, _⟩; exact he.elim u
          rw [hmax, Finset.sum_singleton, matchingProd_empty]
        rw [hd]; exact one_ne_zero
      · have hc2 : Fintype.card V = 2 := by omega
        have hex : ∃ u v : V, u ≠ v := by
          by_contra hnone; push Not at hnone
          have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨hnone⟩
          omega
        obtain ⟨u, v, huv⟩ := hex
        obtain ⟨hadj, _, _, hmax⟩ := hD.isSimpleSymmetric.card_eq_two_structure hconn hc2 u v huv
        rw [deltaMatrix_def, hmax, Finset.sum_singleton, matchingProd_def, Finset.prod_singleton,
          sym2CycleProd_mk]
        exact mul_ne_zero hadj (hD.isSymmetric hadj)
    · have h3 : 3 ≤ Fintype.card V := by omega
      rw [hD.deltaMatrix_eq_prod_alphaCoeff hconn h3]
      intro hprod
      rw [Finset.prod_eq_zero_iff] at hprod
      obtain ⟨q, hqQ, halpha⟩ := hprod
      have hq_np : IsNonPendant (matrixDigraph A) q := mem_nonPendantFinset_iff.mp hqQ
      let pOf : V → V := fun r ↦
        if hr : IsNonPendant (matrixDigraph A) r then
          (hD.pendantNeighbors_nonempty hr).choose
        else r
      have hpOf_mem : ∀ r, IsNonPendant (matrixDigraph A) r →
          pOf r ∈ pendantNeighbors (matrixDigraph A) r := fun r hr ↦ by
        simp only [pOf]
        split_ifs
        exact (hD.pendantNeighbors_nonempty hr).choose_spec
      let v : V → F := fun x ↦ if x ∈ pendantNeighbors (matrixDigraph A) q then A x q else 0
      let w : V → F := fun x ↦
        if x = q then 1
        else if hxp : ∃ r : V, IsNonPendant (matrixDigraph A) r ∧ pOf r = x then
          -(A hxp.choose q / A hxp.choose x)
        else 0
      have hw_pendant : ∀ r, IsNonPendant (matrixDigraph A) r →
          w (pOf r) = -(A r q / A r (pOf r)) := by
        intro r hr
        have hp_mem := mem_pendantNeighbors_iff.mp (hpOf_mem r hr)
        have hne_q : pOf r ≠ q := fun h ↦ hq_np (h ▸ hp_mem.1)
        have hexp : ∃ r' : V, IsNonPendant (matrixDigraph A) r' ∧ pOf r' = pOf r := ⟨r, hr, rfl⟩
        simp only [w, hne_q, ↓reduceIte, hexp, ↓reduceDIte]
        have hr_eq : hexp.choose = r := by
          have h2_mem := mem_pendantNeighbors_iff.mp (hpOf_mem hexp.choose hexp.choose_spec.1)
          rw [hexp.choose_spec.2] at h2_mem
          exact hp_mem.1.eq_of_adj hD.isSimpleSymmetric
            (hD.isSymmetric h2_mem.2) (hD.isSymmetric hp_mem.2)
        rw [hr_eq]
      have hw_other : ∀ x : V, x ≠ q →
          (∀ r, IsNonPendant (matrixDigraph A) r → pOf r ≠ x) → w x = 0 := by
        intro x hxq hnone
        have hnot : ¬ ∃ r : V, IsNonPendant (matrixDigraph A) r ∧ pOf r = x := by
          rintro ⟨r, hr, h⟩; exact hnone r hr h
        simp only [w, hxq, ↓reduceIte, hnot, ↓reduceDIte]
      have hAw : A.mulVec w = v := by
        ext x
        rw [Matrix.mulVec, dotProduct]
        have hsub : insert q ((nonPendantFinset (matrixDigraph A)).image pOf) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hq_not_im : q ∉ (nonPendantFinset (matrixDigraph A)).image pOf := by
          simp only [Finset.mem_image, mem_nonPendantFinset_iff]
          rintro ⟨r, hr, heq⟩
          exact hq_np (heq ▸ (mem_pendantNeighbors_iff.mp (hpOf_mem r hr)).1)
        have hinj : ∀ r₁ ∈ nonPendantFinset (matrixDigraph A),
            ∀ r₂ ∈ nonPendantFinset (matrixDigraph A), pOf r₁ = pOf r₂ → r₁ = r₂ := by
          intro r₁ hr₁ r₂ hr₂ heq
          have h1 := mem_pendantNeighbors_iff.mp
            (hpOf_mem r₁ (mem_nonPendantFinset_iff.mp hr₁))
          have h2 := mem_pendantNeighbors_iff.mp
            (hpOf_mem r₂ (mem_nonPendantFinset_iff.mp hr₂))
          exact h1.1.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric h1.2)
            (heq ▸ hD.isSymmetric h2.2)
        have hsum_eq : ∑ y : V, A x y * w y =
            A x q + ∑ r ∈ nonPendantFinset (matrixDigraph A),
              -(A r q / A r (pOf r)) * A x (pOf r) := by
          have h1 : ∑ y : V, A x y * w y =
              ∑ y ∈ insert q ((nonPendantFinset (matrixDigraph A)).image pOf), A x y * w y := by
            refine (Finset.sum_subset hsub fun y _ hy ↦ ?_).symm
            rw [Finset.mem_insert, Finset.mem_image, not_or] at hy
            rw [hw_other y hy.1 (fun r hr heq ↦ hy.2 ⟨r, mem_nonPendantFinset_iff.mpr hr, heq⟩),
              mul_zero]
          rw [h1, Finset.sum_insert hq_not_im]
          have hwq : w q = 1 := by simp [w]
          rw [hwq, mul_one, Finset.sum_image hinj]
          refine congrArg (A x q + ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
          rw [hw_pendant r (mem_nonPendantFinset_iff.mp hr), mul_comm]
        rw [hsum_eq]
        have hzero_other : ∀ r ∈ nonPendantFinset (matrixDigraph A), r ≠ x →
            -(A r q / A r (pOf r)) * A x (pOf r) = 0 := by
          intro r hr hrx
          have hr_mem := mem_pendantNeighbors_iff.mp
            (hpOf_mem r (mem_nonPendantFinset_iff.mp hr))
          have hAxp : A x (pOf r) = 0 := by
            by_contra hne
            exact hrx (hr_mem.1.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric hne)
              (hD.isSymmetric hr_mem.2)).symm
          rw [hAxp, mul_zero]
        by_cases hx_pen : x ∈ pendantNeighbors (matrixDigraph A) q
        · simp only [v, hx_pen, ↓reduceIte]
          have hx_pen' := mem_pendantNeighbors_iff.mp hx_pen
          rw [Finset.sum_eq_zero fun r hr ↦ hzero_other r hr
            (fun h ↦ (mem_nonPendantFinset_iff.mp hr) (h ▸ hx_pen'.1)), add_zero]
        · simp only [v, hx_pen, ↓reduceIte]
          by_cases hx_np : IsNonPendant (matrixDigraph A) x
          · have hxQ : x ∈ nonPendantFinset (matrixDigraph A) :=
              mem_nonPendantFinset_iff.mpr hx_np
            rw [Finset.sum_eq_single x hzero_other (fun h ↦ (h hxQ).elim)]
            have hx_ne : A x (pOf x) ≠ 0 := (mem_pendantNeighbors_iff.mp (hpOf_mem x hx_np)).2
            rw [neg_mul, div_mul_cancel₀ _ hx_ne, add_neg_cancel]
          · have hx_p : IsPendant (matrixDigraph A) x := by
              rwa [isNonPendant_iff, not_not] at hx_np
            have hAxq : A x q = 0 := by
              by_contra hne
              exact hx_pen (mem_pendantNeighbors_iff.mpr ⟨hx_p, hD.isSymmetric hne⟩)
            rw [hAxq, Finset.sum_eq_zero fun r hr ↦ hzero_other r hr
              (fun h ↦ (mem_nonPendantFinset_iff.mp hr) (h ▸ hx_p)), add_zero]
      have hAv : A.mulVec v = 0 := by
        ext x
        rw [Matrix.mulVec, dotProduct]
        simp only [Pi.zero_apply]
        by_cases hxq : x = q
        · subst hxq
          have hother : ∀ y ∈ Finset.univ, y ∉ pendantNeighbors (matrixDigraph A) x →
              A x y * v y = 0 := fun y _ hy ↦ by simp only [v, hy, ↓reduceIte, mul_zero]
          rw [← Finset.sum_subset (Finset.subset_univ (pendantNeighbors (matrixDigraph A) x))
            hother]
          have hterm : ∀ y ∈ pendantNeighbors (matrixDigraph A) x, A x y * v y = A x y * A y x :=
            fun y hy ↦ by simp only [v, hy, ↓reduceIte]
          rw [Finset.sum_congr rfl hterm, ← alphaCoeff_def]
          exact halpha
        · refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y ∈ pendantNeighbors (matrixDigraph A) q
          · have hy' := mem_pendantNeighbors_iff.mp hy
            have hAxy : A x y = 0 := by
              by_contra hne
              exact hxq (hy'.1.eq_of_adj hD.isSimpleSymmetric (hD.isSymmetric hne)
                (hD.isSymmetric hy'.2))
            rw [hAxy, zero_mul]
          · simp only [v, hy, ↓reduceIte, mul_zero]
      have hv_zero : v = 0 := by
        calc v = A.mulVec w := hAw.symm
          _ = (A * X * A).mulVec w := by rw [hAXA]
          _ = (A * (X * A)).mulVec w := by rw [Matrix.mul_assoc]
          _ = (X * A * A).mulVec w := by rw [← Matrix.mul_assoc A X A, hcomm]
          _ = X.mulVec (A.mulVec (A.mulVec w)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = X.mulVec (A.mulVec v) := by rw [hAw]
          _ = X.mulVec 0 := by rw [hAv]
          _ = 0 := Matrix.mulVec_zero X
      obtain ⟨p₀, hp₀⟩ := hD.pendantNeighbors_nonempty hq_np
      have hv_p₀ : v p₀ = 0 := congrFun hv_zero p₀
      have hp₀_ne : A p₀ q ≠ 0 := hD.isSymmetric (mem_pendantNeighbors_iff.mp hp₀).2
      simp only [v, hp₀, ↓reduceIte] at hv_p₀
      exact hp₀_ne hv_p₀
  · intro hdelta
    let B : Matrix V V F := (deltaMatrix A)⁻¹ • graphicalNumeratorMatrix A
    refine ⟨B, Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mpr ⟨?_, ?_, ?_⟩⟩
    · simp only [B, Matrix.mul_smul, Matrix.smul_mul,
        hD.mul_graphicalNumeratorMatrix_mul hconn, smul_smul, inv_mul_cancel₀ hdelta, one_smul]
    · simp only [B, Matrix.mul_smul, Matrix.smul_mul,
        hD.graphicalNumeratorMatrix_mul_graphicalNumeratorMatrix hconn, smul_smul,
        inv_mul_cancel₀ hdelta, one_smul]
    · simp only [B, Matrix.mul_smul, Matrix.smul_mul, hD.mul_graphicalNumeratorMatrix_comm hconn]

/-- Over any field `F`, for a matrix `A` with strongly connected digraph `D(A) ∈ \mathcal{D}`
and `deltaMatrix A ≠ 0`, `A` is group invertible and
`drazinInverse A = (deltaMatrix A)⁻¹ • graphicalNumeratorMatrix A`, i.e.,
`(drazinInverse A) i j = muEntry A i j / deltaMatrix A`. -/
theorem IsClassD.drazinInverse_eq_deltaMatrix_inv_smul [Fintype V] [DecidableEq V] [Field F]
    {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0) :
    IsGroupInvertible A ∧
      drazinInverse A = (deltaMatrix A)⁻¹ • graphicalNumeratorMatrix A := by
  let B : Matrix V V F := (deltaMatrix A)⁻¹ • graphicalNumeratorMatrix A
  have hAXA : A * B * A = A := by
    simp only [B, Matrix.mul_smul, Matrix.smul_mul,
      hD.mul_graphicalNumeratorMatrix_mul hconn, smul_smul, inv_mul_cancel₀ hdelta, one_smul]
  have hBAB : B * A * B = B := by
    simp only [B, Matrix.mul_smul, Matrix.smul_mul,
      hD.graphicalNumeratorMatrix_mul_graphicalNumeratorMatrix hconn, smul_smul,
      inv_mul_cancel₀ hdelta, one_smul]
  have hcomm : A * B = B * A := by
    simp only [B, Matrix.mul_smul, Matrix.smul_mul, hD.mul_graphicalNumeratorMatrix_comm hconn]
  refine ⟨⟨B, Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mpr ⟨hAXA, hBAB, hcomm⟩⟩, ?_⟩
  exact (Matrix.eq_drazinInverse_of_group_inverse hAXA hBAB hcomm).symm

/-- Entrywise graphical formula: `(drazinInverse A) i j = muEntry A i j / deltaMatrix A`. -/
theorem IsClassD.drazinInverse_apply [Fintype V] [DecidableEq V] [Field F] {A : Matrix V V F}
    (hD : IsClassD (matrixDigraph A)) (hconn : (matrixDigraph A).IsStronglyConnected)
    (hdelta : deltaMatrix A ≠ 0) (i j : V) :
    drazinInverse A i j = muEntry A i j / deltaMatrix A := by
  rw [(hD.drazinInverse_eq_deltaMatrix_inv_smul hconn hdelta).2, Matrix.smul_apply,
    graphicalNumeratorMatrix_apply, smul_eq_mul, div_eq_inv_mul]

/-- Entrywise formula for `A * drazinInverse A` when `D(A) ∈ \mathcal{D}` is strongly connected
and `deltaMatrix A ≠ 0`. -/
theorem IsClassD.mul_drazinInverse_apply [Fintype V] [DecidableEq V] [Field F] {A : Matrix V V F}
    (hD : IsClassD (matrixDigraph A)) (hconn : (matrixDigraph A).IsStronglyConnected)
    (hdelta : deltaMatrix A ≠ 0) (i j : V) :
    (A * drazinInverse A) i j = by
      classical
      exact if i = j then
        if IsNonPendant (matrixDigraph A) i then 1
        else (∑ M ∈ matchedMaxMatchings (matrixDigraph A) i, matchingProd A M) / deltaMatrix A
      else
        if hcond : IsPendant (matrixDigraph A) i ∧ IsPendant (matrixDigraph A) j ∧
            ∃ q : V, (matrixDigraph A).Adj i q ∧ (matrixDigraph A).Adj j q then
          A hcond.2.2.choose j * muEntry A i hcond.2.2.choose / deltaMatrix A
        else 0 := by
  classical
  rw [(hD.drazinInverse_eq_deltaMatrix_inv_smul hconn hdelta).2, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, hD.mul_graphicalNumeratorMatrix_apply hconn i j]
  split_ifs <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hdelta]

/-- Over any field `F`, if `D(A) ∈ \mathcal{D}` is strongly connected, `deltaMatrix A ≠ 0`, and
`i, j` are maximally matchable in `D(A)`, then `drazinInverse A i j ≠ 0`. -/
theorem IsClassD.drazinInverse_ne_zero_of_isMaximallyMatchable [Fintype V] [DecidableEq V]
    [Field F] {A : Matrix V V F} (hD : IsClassD (matrixDigraph A))
    (hconn : (matrixDigraph A).IsStronglyConnected) (hdelta : deltaMatrix A ≠ 0)
    {i j : V} (hmm : IsMaximallyMatchable (matrixDigraph A) i j) :
    drazinInverse A i j ≠ 0 := by
  rw [hD.drazinInverse_apply hconn hdelta]
  refine div_ne_zero ?_ hdelta
  have h1 : Fintype.card V ≠ 1 := hD.card_ne_one
  by_cases hle2 : Fintype.card V ≤ 2
  · by_cases hc0 : Fintype.card V = 0
    · exact (Fintype.card_eq_zero_iff.mp hc0).elim i
    · have hc2 : Fintype.card V = 2 := by omega
      obtain ⟨_, hmu_eq, _⟩ := hD.isSimpleSymmetric.muEntry_card_eq_two hconn hc2 hmm.ne
      rw [hmu_eq]
      exact (hD.isSimpleSymmetric.card_eq_two_structure hconn hc2 i j hmm.ne).1
  · have h3 : 3 ≤ Fintype.card V := by omega
    obtain ⟨hL, M, hM, halt⟩ := isCycleChain_altChain hmm
    have hMmax : IsMaximumMatching (matrixDigraph A) M := mem_maxMatchings_iff.mp hM
    rcases hD.length_eq_two_or_four_of_isAlternatingChain hMmax hL halt with h2 | h4
    · have hpc := hD.isPendantCycle_of_length_two_altChain hMmax hL halt h2
      rcases (isPendantCycle_mk_iff.mp hpc).2 with hip | hjp
      · have hji : (matrixDigraph A).Adj j i := hpc.1.adj_symm
        have hi_mem : i ∈ pendantNeighbors (matrixDigraph A) j :=
          mem_pendantNeighbors_iff.mpr ⟨hip, hji⟩
        rw [hD.muEntry_pendant_neighbor hip hji]
        refine mul_ne_zero hpc.1.adj fun hsum ↦ ?_
        have hfac := hD.deltaMatrix_eq_alphaCoeff_mul_sum_betaBar hconn hi_mem
        rw [hsum, mul_zero] at hfac
        exact hdelta hfac
      · have hij : (matrixDigraph A).Adj i j := hpc.1.adj
        have hj_mem : j ∈ pendantNeighbors (matrixDigraph A) i :=
          mem_pendantNeighbors_iff.mpr ⟨hjp, hij⟩
        rw [hD.muEntry_neighbor_pendant hjp hij]
        refine mul_ne_zero hij fun hsum ↦ ?_
        have hfac := hD.deltaMatrix_eq_alphaCoeff_mul_sum_betaBar hconn hj_mem
        rw [hsum, mul_zero] at hfac
        exact hdelta hfac
    · obtain ⟨hi_p, hj_p⟩ := hD.isPendant_endpoints_of_length_four_altChain hMmax hL halt h4
      obtain ⟨q, hqi, _⟩ := hi_p.existsUnique
      obtain ⟨z, _, hqz_ne, hadj_qz, hzj'⟩ :=
        (hD.altChain_pendant_pendant_iff hconn h3 hi_p hqi.adj_symm hj_p).mp hmm
      have hq_np : IsNonPendant (matrixDigraph A) q := fun hq ↦
        hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hi_p hq hqi.adj
      have hz_np : IsNonPendant (matrixDigraph A) z := fun hz ↦
        hD.isSimpleSymmetric.pendant_not_adj_pendant hconn h3 hz hj_p hzj'
      have hi_mem : i ∈ pendantNeighbors (matrixDigraph A) q :=
        mem_pendantNeighbors_iff.mpr ⟨hi_p, hqi.adj_symm⟩
      have hj_mem : j ∈ pendantNeighbors (matrixDigraph A) z :=
        mem_pendantNeighbors_iff.mpr ⟨hj_p, hzj'⟩
      rw [hD.muEntry_pendant_pendant_adj hconn h3 hi_p hqi.adj_symm hj_p hzj' hqz_ne hadj_qz]
      refine mul_ne_zero ?_ fun hsum ↦ ?_
      · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hqi.adj hadj_qz) hzj')
      · have hfac := hD.deltaMatrix_eq_alphaCoeff_mul_alphaCoeff_mul_sum_betaBar hconn h3
          hq_np hz_np hqz_ne hadj_qz hi_mem hj_mem
        rw [hsum, mul_zero] at hfac
        exact hdelta hfac

end FieldGroupInverse

end Papers.arxiv_2312_08691
