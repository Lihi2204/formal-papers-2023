module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02082.EulerianDistribution
public import Papers.arxiv_2301_02082.MeanSquaredLinking
public import Papers.arxiv_2301_02082.CycleEnumeration

/-!
# Linking Number Bounds and Direct Book-Embedding Expectations

This module formalizes the two-sided linking number bounds (`rev4.tex` lines 747–750), direct
book-embedding expectations for Theorem 10 (, `rev4.tex` lines
823–827), Corollary 8 (, `rev4.tex` lines 708–714), and
Theorem 11 (, `rev4.tex` lines 942–1010), row $i = 5$ of Table 2
(`rev4.tex` line 610), and $i = 1$ boundary counterexamples and non-vacuity witnesses.

## Main declarations

- `abs_linkingNumber_le_interiorEdgeCount_sub_one`, `abs_linkingNumber_le_of_eq_length`:
  two-sided bounds $-(i - 1) \le \ell(P \cup Q) \le i - 1$ and $-n \le \ell(P \cup Q) \le n$.
- `empiricalMeanSqLinking`, `empiricalMeanSqLinking_eq_meanSquaredLinkingOfInteriorEdges`,
  `empiricalMeanSqLinking_eq`, `empiricalMeanSqLinking_one`: direct book-embedding expectation
  $\mathbb{E}[\ell(P \cup Q)^2] = i / 6$ for $i \ge 2$ and $0$ for $i = 1$ (Theorem 10).
- `AllDisjointMonotonicCyclePairs`, `card_allDisjointMonotonicCyclePairs`,
  `unorderedDisjointMonotonicCyclePairEqEquivQuotient`, `pairLeftCycle`, `pairRightCycle`,
  `card_perm_linkingNumber_eq_pairCycles`: quotient correspondence and $\binom{2n-1}{n-1}$
  enumeration of all unordered pairs of disjoint monotonic $n$-cycles in $K_{2n}$.
- `empiricalOverallLinkingProb`, `empiricalOverallLinkingProb_eq_overallLinkingProb`,
  `empiricalTotalMeanSqLinking`, `empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking`:
  direct book-embedding expectations for Corollary 8 and Theorem 11.
- `eulerianLinkingCount_row_five`, `lemma4_counterexample`, `theorem10_counterexample`,
  `exists_disjoint_monotonic_cycles_two_le_interior`: Table 2 row $i = 5$, $i = 1$ boundary
  counterexamples for Lemma 4 and Theorem 10, and a $K_6$ non-vacuity witness with $i \ge 2$.

## Source correspondence

- Section 4 (`rev4.tex` lines 747–750): `abs_linkingNumber_le_interiorEdgeCount_sub_one`,
  `abs_linkingNumber_le_of_eq_length`.
- Section 4, Theorem 10 (, `rev4.tex` lines 823–827):
  `empiricalMeanSqLinking`, `empiricalMeanSqLinking_eq_meanSquaredLinkingOfInteriorEdges`,
  `empiricalMeanSqLinking_eq`, `empiricalMeanSqLinking_one`, and `theorem10_counterexample`.
- Section 4, Corollary 8 (, `rev4.tex` lines 708–714) and
  Theorem 11 (, `rev4.tex` lines 942–1010):
  `AllDisjointMonotonicCyclePairs`, `card_allDisjointMonotonicCyclePairs`,
  `unorderedDisjointMonotonicCyclePairEqEquivQuotient`,
  `empiricalOverallLinkingProb_eq_overallLinkingProb`,
  and `empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking`.
- Section 4, Table 2 (, `rev4.tex`
  line 610): `eulerianLinkingCount_row_five`.

## Formalization notes

- Lemma 4: `lemma4_counterexample` refutes the unqualified claim
  that crossing count is always $2i$, exhibiting $P = (v_1, v_2, v_3)$ and $Q = (v_4, v_5, v_6)$
  in $K_6$ where $i = 1$ and crossing count is $0$.
- Theorem 10: `theorem10_counterexample` refutes the
  unqualified claim that $\mathbb{E}[\ell(P \cup Q)^2] = i / 6$ for all disjoint monotonic
  $n$-cycles, exhibiting the same $i = 1$ pair in $K_6$ where $\mathbb{E}[\ell(P \cup Q)^2] = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

attribute [local instance] instFintypeInteriorEdge

/-! ### Linking number bounds (`rev4.tex` lines 747–750) -/

section LinkingBounds

/-- Two-sided bound `-(i - 1) ≤ linkingNumber σ P Q ≤ i - 1` (`rev4.tex` lines 747–748) for any
two vertex-disjoint monotonic cycles `P` and `Q` in $K_{m+n}$ with `i = P.interiorEdgeCount`
interior edges each and any book-embedding permutation `σ`. -/
theorem abs_linkingNumber_le_interiorEdgeCount_sub_one {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (σ : Equiv.Perm (InteriorEdge (m + n))) :
    -(P.interiorEdgeCount : ℤ) + 1 ≤ linkingNumber σ P Q ∧
      linkingNumber σ P Q ≤ (P.interiorEdgeCount : ℤ) - 1 := by
  classical
  have hpos : 1 ≤ P.interiorEdgeCount := (orientedCycle_interiorEdgeCount_eq hdisj hP hQ).2.1
  by_cases hi1 : P.interiorEdgeCount = 1
  · rw [linkingNumber_eq_zero_of_interiorEdgeCount_one hdisj hP hQ hi1 σ, hi1]
    omega
  · have hi2 : 2 ≤ P.interiorEdgeCount := by omega
    set i := P.interiorEdgeCount
    set l := linkingNumber σ P Q
    have hcard := card_perm_linkingNumber_eq_of_isMonotonic hdisj hP hQ hi2 l
    have hfilt_pos : 0 < ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun τ ↦ linkingNumber τ P Q = l).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩⟩
    have hlhs_pos : 0 < Fintype.card (Equiv.Perm (InteriorEdge (m + n))) *
        eulerianLinkingCount i l := by
      rw [← hcard]
      exact Nat.mul_pos hfilt_pos (Nat.factorial_pos _)
    have heul_pos : 0 < eulerianLinkingCount i l := Nat.pos_of_mul_pos_left hlhs_pos
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have heul0 : eulerianLinkingCount i l = 0 := eulerianLinkingCount_of_lt_one (by omega)
      omega
    · by_contra hgt
      have heul0 : eulerianLinkingCount i l = 0 := by
        rw [eulerianLinkingCount_of_one_le (by omega)]
        exact Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)
      omega

/-- Corollary (`rev4.tex` line 749): for two vertex-disjoint monotonic `n`-cycles `P` and `Q` in
$K_{2n}$, the linking number in any book embedding satisfies `-n ≤ linkingNumber σ P Q ≤ n`. -/
theorem abs_linkingNumber_le_of_eq_length {n : ℕ}
    {P Q : OrientedCycle (n + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (σ : Equiv.Perm (InteriorEdge (n + n))) :
    -(n : ℤ) ≤ linkingNumber σ P Q ∧ linkingNumber σ P Q ≤ (n : ℤ) := by
  have hb := abs_linkingNumber_le_interiorEdgeCount_sub_one hdisj hP hQ σ
  have hle : P.interiorEdgeCount ≤ n := by
    have := (orientedCycle_interiorEdgeCount_eq hdisj hP hQ).2.2
    omega
  omega

end LinkingBounds

/-! ### Direct book-embedding expectation for Theorem 10 -/

section EmpiricalMeanSqLinking

/-- Empirical mean squared linking number $\mathbb{E}[\ell(P \cup Q)^2]$ of two oriented cycles
`P` and `Q` in $K_{m+n}$ averaged uniformly over all book-embedding permutations
`σ : Equiv.Perm (InteriorEdge (m + n))`. -/
noncomputable def empiricalMeanSqLinking {m n : ℕ}
    (P : OrientedCycle (m + n) m) (Q : OrientedCycle (m + n) n) : ℚ :=
  (∑ σ : Equiv.Perm (InteriorEdge (m + n)), (linkingNumber σ P Q : ℚ) ^ 2) /
    (Fintype.card (Equiv.Perm (InteriorEdge (m + n))) : ℚ)

/-- Definitional formula for `empiricalMeanSqLinking`. -/
theorem empiricalMeanSqLinking_def {m n : ℕ}
    (P : OrientedCycle (m + n) m) (Q : OrientedCycle (m + n) n) :
    empiricalMeanSqLinking P Q =
      (∑ σ : Equiv.Perm (InteriorEdge (m + n)), (linkingNumber σ P Q : ℚ) ^ 2) /
        (Fintype.card (Equiv.Perm (InteriorEdge (m + n))) : ℚ) := rfl

/-- For any two vertex-disjoint monotonic cycles `P` and `Q` in $K_{m+n}$, the empirical mean
squared linking number over all book embeddings equals `meanSquaredLinkingOfInteriorEdges
P.interiorEdgeCount`. -/
theorem empiricalMeanSqLinking_eq_meanSquaredLinkingOfInteriorEdges {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic) :
    empiricalMeanSqLinking P Q = meanSquaredLinkingOfInteriorEdges P.interiorEdgeCount := by
  classical
  rw [empiricalMeanSqLinking_def, meanSquaredLinkingOfInteriorEdges_def]
  set i := P.interiorEdgeCount
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))),
      linkingNumber σ P Q ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1) := by
    intro σ _
    exact Finset.mem_Icc.mpr (abs_linkingNumber_le_interiorEdgeCount_sub_one hdisj hP hQ σ)
  rw [(Finset.sum_fiberwise_of_maps_to hmaps
    (fun σ : Equiv.Perm (InteriorEdge (m + n)) ↦ (linkingNumber σ P Q : ℚ) ^ 2)).symm]
  have hfib :
      (∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (InteriorEdge (m + n)) ↦
          linkingNumber σ P Q = l),
          (linkingNumber σ P Q : ℚ) ^ 2) =
      ∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1),
        (((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
          fun σ ↦ linkingNumber σ P Q = l).card : ℚ) * (l : ℚ) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hconst :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (InteriorEdge (m + n)) ↦
          linkingNumber σ P Q = l),
          (linkingNumber σ P Q : ℚ) ^ 2) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (InteriorEdge (m + n)) ↦
          linkingNumber σ P Q = l),
          (l : ℚ) ^ 2 :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl_mem ↦ ?_
  rw [← div_eq_mul_inv]
  have hpos : 1 ≤ i := (orientedCycle_interiorEdgeCount_eq hdisj hP hQ).2.1
  by_cases hi1 : i = 1
  · by_cases hl0 : l = 0
    · subst hl0
      simp
    · rw [Finset.mem_Icc] at hl_mem
      omega
  · have hi2 : 2 ≤ i := by omega
    rw [mul_div_right_comm, mul_comm, prob_linkingNumber_eq_of_isMonotonic hdisj hP hQ hi2 l]

/-- **Theorem 10 (, `2 ≤ i`)**: for two vertex-disjoint monotonic
cycles `P` and `Q` in $K_{m+n}$ with `2 ≤ P.interiorEdgeCount`, the empirical mean squared
linking number over all book embeddings equals `P.interiorEdgeCount / 6`. -/
theorem empiricalMeanSqLinking_eq {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : 2 ≤ P.interiorEdgeCount) :
    empiricalMeanSqLinking P Q = (P.interiorEdgeCount : ℚ) / 6 := by
  rw [empiricalMeanSqLinking_eq_meanSquaredLinkingOfInteriorEdges hdisj hP hQ,
    meanSquaredLinkingOfInteriorEdges_eq hi]

/-- **Theorem 10 (, `i = 1` boundary case)**: when two
vertex-disjoint monotonic cycles `P` and `Q` in $K_{m+n}$ have a single interior edge each, their
empirical mean squared linking number vanishes. -/
theorem empiricalMeanSqLinking_one {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : P.interiorEdgeCount = 1) :
    empiricalMeanSqLinking P Q = 0 := by
  rw [empiricalMeanSqLinking_eq_meanSquaredLinkingOfInteriorEdges hdisj hP hQ, hi,
    meanSquaredLinkingOfInteriorEdges_one]

end EmpiricalMeanSqLinking

/-! ### Unordered cycle pairs and direct expectations for Corollary 8 and Theorem 11 -/

section OverallEmpiricalExpectations

/-- Type of all unordered pairs `s(A, B)` of disjoint `n`-element vertex subsets of `Fin (n + n)`,
representing all unordered pairs of disjoint undirected monotonic `n`-cycles in $K_{2n}$. -/
def AllDisjointMonotonicCyclePairs (n : ℕ) : Type :=
  { e : Sym2 (Finset (Fin (n + n))) //
    ∀ a b, e = s(a, b) → a.card = n ∧ b.card = n ∧ Disjoint a b }

/-- `Fintype` instance on `AllDisjointMonotonicCyclePairs n`. -/
@[instance_reducible]
noncomputable instance instFintypeAllDisjointMonotonicCyclePairs (n : ℕ) :
    Fintype (AllDisjointMonotonicCyclePairs n) := by
  classical
  exact Subtype.fintype _

private lemma boundaryTransitionCount_map_finCongr' {N M : ℕ} (h : N = M) (S : Finset (Fin N)) :
    boundaryTransitionCount M (S.map (finCongr h).toEmbedding) = boundaryTransitionCount N S := by
  subst h
  simp

private lemma finset_map_finCongr_cancel' {N M : ℕ} (h : N = M) (S : Finset (Fin N)) :
    (S.map (finCongr h).toEmbedding).map (finCongr h.symm).toEmbedding = S := by
  subst h
  simp

private lemma sdiff_eq_of_disjoint_of_card' {m n : ℕ} {S T : Finset (Fin (m + n))}
    (hS : S.card = m) (hT : T.card = n) (hdisj : Disjoint S T) : T = Finset.univ \ S := by
  refine Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hx⟩) ?_
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin, hS] at hsub
  rw [hT]
  omega

private noncomputable def pairEdgeCount {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) : ℕ :=
  Sym2.lift
    ⟨fun a b ↦ min (boundaryTransitionCount (n + n) a) (boundaryTransitionCount (n + n) b),
     fun _ _ ↦ min_comm _ _⟩ p.1

private lemma pairEdgeCount_eq_left_and_right {n : ℕ} (p : AllDisjointMonotonicCyclePairs n)
    {a b : Finset (Fin (n + n))} (hab : p.1 = s(a, b)) :
    pairEdgeCount p = boundaryTransitionCount (n + n) a ∧
      pairEdgeCount p = boundaryTransitionCount (n + n) b := by
  obtain ⟨ha, hb, hdisj⟩ := p.2 a b hab
  have hb_compl : b = Finset.univ \ a := sdiff_eq_of_disjoint_of_card' ha hb hdisj
  have hc_eq : boundaryTransitionCount (n + n) b = boundaryTransitionCount (n + n) a := by
    rw [hb_compl, boundaryTransitionCount_compl]
  have hval : pairEdgeCount p =
      min (boundaryTransitionCount (n + n) a) (boundaryTransitionCount (n + n) b) := by
    dsimp only [pairEdgeCount]
    rw [hab, Sym2.lift_mk]
  have hleft : pairEdgeCount p = boundaryTransitionCount (n + n) a := by
    rw [hval, hc_eq, min_self]
  exact ⟨hleft, hleft.trans hc_eq.symm⟩

private lemma pairEdgeCount_mem_Icc {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) :
    pairEdgeCount p ∈ Finset.Icc 1 n := by
  rcases p with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb, hdisj⟩ := he a b rfl
    have hpe := (pairEdgeCount_eq_left_and_right ⟨s(a, b), he⟩ rfl).1
    let P := strictlyIncreasingCycleOfFinset hn a ha
    let Q := strictlyIncreasingCycleOfFinset hn b hb
    have hdisjC : DisjointCycles P Q := by
      rw [disjointCycles_iff, Set.disjoint_left]
      rintro x ⟨r, rfl⟩ ⟨s, hs⟩
      have hxP : P.verts r ∈ a := by
        rw [← strictlyIncreasingCycleOfFinset_image hn a ha]
        exact Finset.mem_image_of_mem P.verts (Finset.mem_univ r)
      have hxQ : P.verts r ∈ b := by
        rw [← strictlyIncreasingCycleOfFinset_image hn b hb, ← hs]
        exact Finset.mem_image_of_mem Q.verts (Finset.mem_univ s)
      exact Finset.disjoint_left.mp hdisj hxP hxQ
    have hbounds := orientedCycle_interiorEdgeCount_eq hdisjC
      (Or.inl (strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hn a ha))
      (Or.inl (strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hn b hb))
    rw [strictlyIncreasingCycleOfFinset_interiorEdgeCount, ← hpe] at hbounds
    exact Finset.mem_Icc.mpr ⟨hbounds.2.1, by omega⟩

private lemma card_filter_pairEdgeCount_eq (n i : ℕ) :
    ((Finset.univ : Finset (AllDisjointMonotonicCyclePairs n)).filter
      fun p ↦ pairEdgeCount p = i).card =
    Fintype.card (DisjointMonotonicCyclePairEq n i) := by
  classical
  rw [← Fintype.card_subtype]
  let emb : Fin (n + n) ↪ Fin (2 * n) := (finCongr (two_mul n).symm).toEmbedding
  let emb' : Fin (2 * n) ↪ Fin (n + n) := (finCongr (two_mul n)).toEmbedding
  have hcancel1 : ∀ e : Sym2 (Finset (Fin (n + n))),
      (e.map (Finset.map emb)).map (Finset.map emb') = e :=
    Sym2.ind fun a b ↦ by
      rw [Sym2.map_mk, Sym2.map_mk, finset_map_finCongr_cancel', finset_map_finCongr_cancel']
  have hcancel2 : ∀ e : Sym2 (Finset (Fin (2 * n))),
      (e.map (Finset.map emb')).map (Finset.map emb) = e :=
    Sym2.ind fun a b ↦ by
      rw [Sym2.map_mk, Sym2.map_mk, finset_map_finCongr_cancel', finset_map_finCongr_cancel']
  let hequiv :
      { p : AllDisjointMonotonicCyclePairs n // pairEdgeCount p = i } ≃
        DisjointMonotonicCyclePairEq n i :=
    { toFun := fun ⟨⟨e, he⟩, hp⟩ ↦
        ⟨e.map (Finset.map emb), by
          induction e using Sym2.ind with
          | _ a b =>
            intro a' b' hab'
            obtain ⟨ha, hb, hdisj⟩ := he a b rfl
            obtain ⟨hca, hcb⟩ := pairEdgeCount_eq_left_and_right ⟨s(a, b), he⟩ rfl
            rw [Sym2.map_mk, Sym2.eq_iff] at hab'
            rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by rw [Finset.card_map]; exact ha, by rw [Finset.card_map]; exact hb,
                (Finset.disjoint_map _).mpr hdisj,
                by rw [boundaryTransitionCount_map_finCongr', ← hca, hp],
                by rw [boundaryTransitionCount_map_finCongr', ← hcb, hp]⟩
            · exact ⟨by rw [Finset.card_map]; exact hb, by rw [Finset.card_map]; exact ha,
                ((Finset.disjoint_map _).mpr hdisj).symm,
                by rw [boundaryTransitionCount_map_finCongr', ← hcb, hp],
                by rw [boundaryTransitionCount_map_finCongr', ← hca, hp]⟩⟩
      invFun := fun ⟨e, he⟩ ↦
        ⟨⟨e.map (Finset.map emb'), by
            induction e using Sym2.ind with
            | _ a' b' =>
              intro a b hab
              obtain ⟨ha', hb', hdisj', _, _⟩ := he a' b' rfl
              rw [Sym2.map_mk, Sym2.eq_iff] at hab
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by rw [Finset.card_map]; exact ha', by rw [Finset.card_map]; exact hb',
                  (Finset.disjoint_map _).mpr hdisj'⟩
              · exact ⟨by rw [Finset.card_map]; exact hb', by rw [Finset.card_map]; exact ha',
                  ((Finset.disjoint_map _).mpr hdisj').symm⟩⟩,
          by
            induction e using Sym2.ind with
            | _ a' b' =>
              obtain ⟨_, _, _, hca', _⟩ := he a' b' rfl
              have hpe := (pairEdgeCount_eq_left_and_right
                ⟨s(a'.map emb', b'.map emb'), by
                  intro a b hab
                  rw [Sym2.eq_iff] at hab
                  obtain ⟨ha', hb', hdisj', _, _⟩ := he a' b' rfl
                  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨by rw [Finset.card_map]; exact ha', by rw [Finset.card_map]; exact hb',
                      (Finset.disjoint_map _).mpr hdisj'⟩
                  · exact ⟨by rw [Finset.card_map]; exact hb', by rw [Finset.card_map]; exact ha',
                      ((Finset.disjoint_map _).mpr hdisj').symm⟩⟩
                rfl).1
              change pairEdgeCount ⟨s(a'.map emb', b'.map emb'), _⟩ = i
              rw [hpe, boundaryTransitionCount_map_finCongr', hca']⟩
      left_inv := fun ⟨⟨e, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (hcancel1 e))
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (hcancel2 e) }
  exact Fintype.card_congr hequiv

/-- Total number of unordered pairs of disjoint monotonic `n`-cycles in $K_{2n}$ (`3 ≤ n`) equals
$\binom{2n - 1}{n - 1}$. -/
theorem card_allDisjointMonotonicCyclePairs {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (AllDisjointMonotonicCyclePairs n) = (2 * n - 1).choose (n - 1) := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := pairEdgeCount) (t := Finset.Icc 1 n)
      (fun p _ ↦ pairEdgeCount_mem_Icc hn p)]
  simp_rw [card_filter_pairEdgeCount_eq]
  exact sum_card_disjointMonotonicCyclePairEq hn

/-- Equivalence between `DisjointMonotonicCyclePairEq n i` and unordered pairs
`s(c₁, c₂) : Sym2 (UndirectedMonotonicCycle (2 * n) n)` of undirected monotonic `n`-cycles with
disjoint vertex sets and `i` interior edges each. -/
noncomputable def unorderedDisjointMonotonicCyclePairEqEquivQuotient {n i : ℕ} (hn : 3 ≤ n) :
    DisjointMonotonicCyclePairEq n i ≃
      { e : Sym2 (UndirectedMonotonicCycle (2 * n) n) //
        ∀ c₁ c₂, e = s(c₁, c₂) →
          Disjoint (undirectedMonotonicCycleEquivFinset hn c₁).1
            (undirectedMonotonicCycleEquivFinset hn c₂).1 ∧
          c₁.interiorEdgeCount = i ∧ c₂.interiorEdgeCount = i } := by
  let eqv : UndirectedMonotonicCycle (2 * n) n ≃ { S : Finset (Fin (2 * n)) // S.card = n } :=
    undirectedMonotonicCycleEquivFinset hn
  let defaultS : { S : Finset (Fin (2 * n)) // S.card = n } :=
    ⟨Finset.Iio ⟨n, by omega⟩, by simp⟩
  let toSym2 : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) →
      Sym2 (UndirectedMonotonicCycle (2 * n) n) := fun a b ↦
    if h : a.card = n ∧ b.card = n then
      s(eqv.symm ⟨a, h.1⟩, eqv.symm ⟨b, h.2⟩)
    else
      s(eqv.symm defaultS, eqv.symm defaultS)
  have htoSym2_symm : ∀ a b, toSym2 a b = toSym2 b a := by
    intro a b
    dsimp only [toSym2]
    by_cases h : a.card = n ∧ b.card = n
    · have h' : b.card = n ∧ a.card = n := ⟨h.2, h.1⟩
      rw [dite_eq_left h, dite_eq_left h', Sym2.eq_swap]
    · have h' : ¬ (b.card = n ∧ a.card = n) := fun hb ↦ h ⟨hb.2, hb.1⟩
      rw [dite_eq_right h, dite_eq_right h']
  refine
    { toFun := fun ⟨e, he⟩ ↦
        ⟨Sym2.lift ⟨toSym2, htoSym2_symm⟩ e, by
          induction e using Sym2.ind with
          | _ a b =>
            intro c₁ c₂ hc
            obtain ⟨ha, hb, hdisj, hca, hcb⟩ := he a b rfl
            rw [Sym2.lift_mk] at hc
            dsimp only [toSym2] at hc
            rw [dite_eq_left ⟨ha, hb⟩, Sym2.eq_iff] at hc
            rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h1 : (eqv (eqv.symm ⟨a, ha⟩)).1 = a :=
                congrArg Subtype.val (eqv.apply_symm_apply _)
              have h2 : (eqv (eqv.symm ⟨b, hb⟩)).1 = b :=
                congrArg Subtype.val (eqv.apply_symm_apply _)
              refine ⟨by rw [h1, h2]; exact hdisj, ?_, ?_⟩
              · rw [UndirectedMonotonicCycle.interiorEdgeCount_eq_boundaryTransitionCount hn,
                  h1, hca]
              · rw [UndirectedMonotonicCycle.interiorEdgeCount_eq_boundaryTransitionCount hn,
                  h2, hcb]
            · have h1 : (eqv (eqv.symm ⟨a, ha⟩)).1 = a :=
                congrArg Subtype.val (eqv.apply_symm_apply _)
              have h2 : (eqv (eqv.symm ⟨b, hb⟩)).1 = b :=
                congrArg Subtype.val (eqv.apply_symm_apply _)
              refine ⟨by rw [h1, h2]; exact hdisj.symm, ?_, ?_⟩
              · rw [UndirectedMonotonicCycle.interiorEdgeCount_eq_boundaryTransitionCount hn,
                  h2, hcb]
              · rw [UndirectedMonotonicCycle.interiorEdgeCount_eq_boundaryTransitionCount hn,
                  h1, hca]⟩
      invFun := fun ⟨e', he'⟩ ↦
        ⟨e'.map (fun c ↦ (eqv c).1), by
          induction e' using Sym2.ind with
          | _ c₁ c₂ =>
            intro a b hab
            obtain ⟨hdisj, hc1, hc2⟩ := he' c₁ c₂ rfl
            rw [Sym2.map_mk, Sym2.eq_iff] at hab
            rw [UndirectedMonotonicCycle.interiorEdgeCount_eq_boundaryTransitionCount hn]
              at hc1 hc2
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(eqv c₁).2, (eqv c₂).2, hdisj, hc1, hc2⟩
            · exact ⟨(eqv c₂).2, (eqv c₁).2, hdisj.symm, hc2, hc1⟩⟩
      left_inv := fun x ↦ Subtype.ext <| by
        rcases x with ⟨e, he⟩
        dsimp only
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨ha, hb, _, _, _⟩ := he a b rfl
          rw [Sym2.lift_mk]
          dsimp only [toSym2]
          rw [dite_eq_left ⟨ha, hb⟩, Sym2.map_mk]
          have h1 : (eqv (eqv.symm ⟨a, ha⟩)).1 = a :=
            congrArg Subtype.val (eqv.apply_symm_apply _)
          have h2 : (eqv (eqv.symm ⟨b, hb⟩)).1 = b :=
            congrArg Subtype.val (eqv.apply_symm_apply _)
          rw [h1, h2]
      right_inv := fun y ↦ Subtype.ext <| by
        rcases y with ⟨e', _⟩
        dsimp only
        induction e' using Sym2.ind with
        | _ c₁ c₂ =>
          rw [Sym2.map_mk, Sym2.lift_mk]
          dsimp only [toSym2]
          rw [dite_eq_left ⟨(eqv c₁).2, (eqv c₂).2⟩]
          simp [eqv.symm_apply_apply] }

/-- Every unordered pair `p : AllDisjointMonotonicCyclePairs n` admits a representative `(a, b)`. -/
theorem exists_pair_sets {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    ∃ a b, p.1 = s(a, b) := by
  rcases p with ⟨e, _⟩
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- Canonical left vertex subset extracted from an unordered pair
`p : AllDisjointMonotonicCyclePairs n`. -/
noncomputable def pairLeftSet {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    Finset (Fin (n + n)) :=
  Classical.choose (exists_pair_sets p)

/-- Canonical right vertex subset extracted from an unordered pair
`p : AllDisjointMonotonicCyclePairs n`. -/
noncomputable def pairRightSet {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    Finset (Fin (n + n)) :=
  Classical.choose (Classical.choose_spec (exists_pair_sets p))

/-- The pair `p.1` equals `s(pairLeftSet p, pairRightSet p)`. -/
theorem pairSets_eq {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    p.1 = s(pairLeftSet p, pairRightSet p) :=
  Classical.choose_spec (Classical.choose_spec (exists_pair_sets p))

/-- Cardinality of `pairLeftSet p` is `n`. -/
theorem pairLeftSet_card {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    (pairLeftSet p).card = n :=
  (p.2 _ _ (pairSets_eq p)).1

/-- Cardinality of `pairRightSet p` is `n`. -/
theorem pairRightSet_card {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    (pairRightSet p).card = n :=
  (p.2 _ _ (pairSets_eq p)).2.1

/-- `pairLeftSet p` and `pairRightSet p` are disjoint. -/
theorem pairSets_disjoint {n : ℕ} (p : AllDisjointMonotonicCyclePairs n) :
    Disjoint (pairLeftSet p) (pairRightSet p) :=
  (p.2 _ _ (pairSets_eq p)).2.2

/-- Canonical strictly increasing left `n`-cycle associated to an unordered pair
`p : AllDisjointMonotonicCyclePairs n` (`3 ≤ n`). -/
noncomputable def pairLeftCycle {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) : OrientedCycle (n + n) n :=
  strictlyIncreasingCycleOfFinset hn (pairLeftSet p) (pairLeftSet_card p)

/-- Canonical strictly increasing right `n`-cycle associated to an unordered pair
`p : AllDisjointMonotonicCyclePairs n` (`3 ≤ n`). -/
noncomputable def pairRightCycle {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) : OrientedCycle (n + n) n :=
  strictlyIncreasingCycleOfFinset hn (pairRightSet p) (pairRightSet_card p)

/-- The canonical left and right cycles of any pair `p : AllDisjointMonotonicCyclePairs n` are
vertex-disjoint. -/
theorem pairCycles_disjoint {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) :
    DisjointCycles (pairLeftCycle hn p) (pairRightCycle hn p) := by
  rw [disjointCycles_iff, Set.disjoint_left]
  rintro x ⟨r, rfl⟩ ⟨s, hs⟩
  have hxL : (pairLeftCycle hn p).verts r ∈ pairLeftSet p :=
    (pairLeftSet p).orderEmbOfFin_mem (pairLeftSet_card p) r
  have hxR : (pairLeftCycle hn p).verts r ∈ pairRightSet p :=
    hs ▸ (pairRightSet p).orderEmbOfFin_mem (pairRightSet_card p) s
  exact Finset.disjoint_left.mp (pairSets_disjoint p) hxL hxR

/-- Both canonical cycles `pairLeftCycle hn p` and `pairRightCycle hn p` are strictly increasing. -/
theorem pairCycles_isStrictlyIncreasing {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) :
    (pairLeftCycle hn p).IsStrictlyIncreasing ∧
      (pairRightCycle hn p).IsStrictlyIncreasing :=
  ⟨strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hn _ _,
   strictlyIncreasingCycleOfFinset_isStrictlyIncreasing hn _ _⟩

/-- The canonical left and right cycles of `p : AllDisjointMonotonicCyclePairs n` have equal
interior edge counts. -/
theorem pairLeftCycle_interiorEdgeCount_eq_right {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) :
    (pairLeftCycle hn p).interiorEdgeCount = (pairRightCycle hn p).interiorEdgeCount :=
  (orientedCycle_interiorEdgeCount_eq (pairCycles_disjoint hn p)
    (Or.inl (pairCycles_isStrictlyIncreasing hn p).1)
    (Or.inl (pairCycles_isStrictlyIncreasing hn p).2)).1

private lemma pairLeftCycle_interiorEdgeCount_eq_pairEdgeCount {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n) :
    (pairLeftCycle hn p).interiorEdgeCount = pairEdgeCount p := by
  dsimp only [pairLeftCycle]
  rw [strictlyIncreasingCycleOfFinset_interiorEdgeCount,
    (pairEdgeCount_eq_left_and_right p (pairSets_eq p)).1]

/-- For ANY two monotonic oriented `n`-cycles `P` and `Q` in $K_{2n}$ whose vertex sets form
`p.1`, the number of book-embedding permutations realizing linking number `l` equals the
corresponding count for the canonical representative `(pairLeftCycle hn p, pairRightCycle hn p)`. -/
theorem card_perm_linkingNumber_eq_pairCycles {n : ℕ} (hn : 3 ≤ n)
    (p : AllDisjointMonotonicCyclePairs n)
    {P Q : OrientedCycle (n + n) n}
    (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hsets : s(Finset.univ.image P.verts, Finset.univ.image Q.verts) = p.1) (l : ℤ) :
    ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
      fun σ ↦ linkingNumber σ P Q = l).card =
    ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
      fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = l).card := by
  obtain ⟨_, _, hdisj_sets⟩ := p.2 _ _ hsets.symm
  have hdisj : DisjointCycles P Q := by
    rw [disjointCycles_iff, Set.disjoint_left]
    rintro x ⟨r, rfl⟩ ⟨s, hs⟩
    exact Finset.disjoint_left.mp hdisj_sets
      (Finset.mem_image_of_mem P.verts (Finset.mem_univ r))
      (hs ▸ Finset.mem_image_of_mem Q.verts (Finset.mem_univ s))
  have hsets' : s(Finset.univ.image P.verts, Finset.univ.image Q.verts) =
      s(pairLeftSet p, pairRightSet p) := hsets.trans (pairSets_eq p)
  rw [Sym2.eq_iff] at hsets'
  obtain ⟨hca, hcb⟩ := pairEdgeCount_eq_left_and_right p (pairSets_eq p)
  have hi_eq : P.interiorEdgeCount = (pairLeftCycle hn p).interiorEdgeCount := by
    rw [interiorEdgeCount_eq_boundaryTransitionCount hP,
      pairLeftCycle_interiorEdgeCount_eq_pairEdgeCount]
    rcases hsets' with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, ← hca]
    · rw [h1, ← hcb]
  have hdisj0 := pairCycles_disjoint hn p
  have hP0 : (pairLeftCycle hn p).IsMonotonic := Or.inl (pairCycles_isStrictlyIncreasing hn p).1
  have hQ0 : (pairRightCycle hn p).IsMonotonic := Or.inl (pairCycles_isStrictlyIncreasing hn p).2
  have hpos : 1 ≤ P.interiorEdgeCount := (orientedCycle_interiorEdgeCount_eq hdisj hP hQ).2.1
  by_cases hi1 : P.interiorEdgeCount = 1
  · have hi1' : (pairLeftCycle hn p).interiorEdgeCount = 1 := hi_eq.symm.trans hi1
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      linkingNumber_eq_zero_of_interiorEdgeCount_one hdisj hP hQ hi1 σ,
      linkingNumber_eq_zero_of_interiorEdgeCount_one hdisj0 hP0 hQ0 hi1' σ]
  · have hi2 : 2 ≤ P.interiorEdgeCount := by omega
    have hi2' : 2 ≤ (pairLeftCycle hn p).interiorEdgeCount := hi_eq ▸ hi2
    have hc1 := card_perm_linkingNumber_eq_of_isMonotonic hdisj hP hQ hi2 l
    have hc2 := card_perm_linkingNumber_eq_of_isMonotonic hdisj0 hP0 hQ0 hi2' l
    rw [hi_eq] at hc1
    exact Nat.mul_right_cancel (Nat.factorial_pos _) (hc1.trans hc2.symm)

/-- Empirical overall probability that two uniformly chosen disjoint monotonic `n`-cycles in
$K_{2n}$ (`3 ≤ n`) have linking number `l` in a uniform random book embedding. -/
noncomputable def empiricalOverallLinkingProb (n : ℕ) (hn : 3 ≤ n) (l : ℤ) : ℚ :=
  (((Finset.univ : Finset (AllDisjointMonotonicCyclePairs n ×
      Equiv.Perm (InteriorEdge (n + n)))).filter
    fun q ↦ linkingNumber q.2 (pairLeftCycle hn q.1) (pairRightCycle hn q.1) = l).card : ℚ) /
  (Fintype.card (AllDisjointMonotonicCyclePairs n ×
    Equiv.Perm (InteriorEdge (n + n))) : ℚ)

/-- Definitional formula for `empiricalOverallLinkingProb`. -/
theorem empiricalOverallLinkingProb_def (n : ℕ) (hn : 3 ≤ n) (l : ℤ) :
    empiricalOverallLinkingProb n hn l =
      (((Finset.univ : Finset (AllDisjointMonotonicCyclePairs n ×
          Equiv.Perm (InteriorEdge (n + n)))).filter
        fun q ↦ linkingNumber q.2 (pairLeftCycle hn q.1) (pairRightCycle hn q.1) = l).card : ℚ) /
      (Fintype.card (AllDisjointMonotonicCyclePairs n ×
        Equiv.Perm (InteriorEdge (n + n))) : ℚ) := rfl

/-- **Corollary 8**: the direct book-embedding proportion
`empiricalOverallLinkingProb n hn l` equals `overallLinkingProb n l`. -/
theorem empiricalOverallLinkingProb_eq_overallLinkingProb (n : ℕ) (hn : 3 ≤ n) (l : ℤ) :
    empiricalOverallLinkingProb n hn l = overallLinkingProb n l := by
  classical
  rw [empiricalOverallLinkingProb_def, overallLinkingProb_def]
  have hnum_split :
      (((Finset.univ : Finset (AllDisjointMonotonicCyclePairs n ×
          Equiv.Perm (InteriorEdge (n + n)))).filter
        fun q ↦ linkingNumber q.2 (pairLeftCycle hn q.1) (pairRightCycle hn q.1) = l).card : ℚ) =
      ∑ p : AllDisjointMonotonicCyclePairs n,
        (((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
          fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = l).card : ℚ) := by
    have hnat :
        ((Finset.univ : Finset (AllDisjointMonotonicCyclePairs n ×
            Equiv.Perm (InteriorEdge (n + n)))).filter
          fun q ↦ linkingNumber q.2 (pairLeftCycle hn q.1) (pairRightCycle hn q.1) = l).card =
        ∑ p : AllDisjointMonotonicCyclePairs n,
          ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
            fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = l).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  rw [hnum_split,
    ← Finset.sum_fiberwise_of_maps_to
      (g := pairEdgeCount) (t := Finset.Icc 1 n) (fun p _ ↦ pairEdgeCount_mem_Icc hn p)]
  have hfib_sum :
      (∑ i ∈ Finset.Icc 1 n,
        ∑ p ∈ Finset.univ.filter (fun p : AllDisjointMonotonicCyclePairs n ↦ pairEdgeCount p = i),
          (((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
            fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = l).card : ℚ)) =
      (∑ i ∈ Finset.Icc 1 n,
        (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ) * eulerianLinkingProb i l) *
      (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hterm : ∀ p ∈ Finset.univ.filter
        (fun p : AllDisjointMonotonicCyclePairs n ↦ pairEdgeCount p = i),
        (((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
          fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = l).card : ℚ) =
        eulerianLinkingProb i l * (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) := by
      intro p hp
      have hpe : pairEdgeCount p = i := (Finset.mem_filter.mp hp).2
      have hdisj := pairCycles_disjoint hn p
      have hP : (pairLeftCycle hn p).IsMonotonic := Or.inl (pairCycles_isStrictlyIncreasing hn p).1
      have hQ : (pairRightCycle hn p).IsMonotonic := Or.inl (pairCycles_isStrictlyIncreasing hn p).2
      have hi_p : (pairLeftCycle hn p).interiorEdgeCount = i :=
        (pairLeftCycle_interiorEdgeCount_eq_pairEdgeCount hn p).trans hpe
      by_cases hi1 : i = 1
      · subst hi1
        have hzero : ∀ σ : Equiv.Perm (InteriorEdge (n + n)),
            linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = 0 :=
          linkingNumber_eq_zero_of_interiorEdgeCount_one hdisj hP hQ hi_p
        by_cases hl0 : l = 0
        · subst hl0
          have hall : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
              fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = 0) =
              Finset.univ := by
            ext σ; simp [hzero σ]
          rw [hall, Finset.card_univ, eulerianLinkingProb_def, eulerianLinkingCount_row_one]
          norm_num
        · have hemp : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
              fun σ ↦ linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) = l) = ∅ := by
            ext σ; simp [hzero σ, Ne.symm hl0]
          rw [hemp, Finset.card_empty, Nat.cast_zero, eulerianLinkingProb_def]
          by_cases h1l : 1 ≤ (1 : ℤ) + l
          · rw [eulerianLinkingCount_of_one_le h1l]
            simp only [Nat.cast_one, add_sub_cancel_left, Nat.reduceMul, Nat.add_one_sub_one]
            rw [Nat.eulerianNumber_eq_zero_of_le (n := 1) (k := l.toNat) (by omega) (by omega)]
            simp
          · rw [eulerianLinkingCount_of_lt_one (not_le.mp h1l)]; simp
      · have hi2 : 2 ≤ i := by omega
        have hprob := prob_linkingNumber_eq_of_isMonotonic hdisj hP hQ (hi_p ▸ hi2) l
        rw [hi_p] at hprob
        have hperm_ne : (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [div_eq_iff hperm_ne] at hprob
        exact hprob
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_pairEdgeCount_eq, nsmul_eq_mul]
    ring
  have hsum_den :
      (∑ i ∈ Finset.Icc 1 n, (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ)) =
      ((2 * n - 1).choose (n - 1) : ℚ) := by
    exact_mod_cast sum_card_disjointMonotonicCyclePairEq hn
  rw [hfib_sum, Fintype.card_prod, Nat.cast_mul, card_allDisjointMonotonicCyclePairs hn, hsum_den]
  have hperm_ne : (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_right _ _ hperm_ne

/-- Empirical overall mean squared linking number of two uniformly chosen disjoint monotonic
`n`-cycles in $K_{2n}$ (`3 ≤ n`) across all random book embeddings. -/
noncomputable def empiricalTotalMeanSqLinking (n : ℕ) (hn : 3 ≤ n) : ℚ :=
  (∑ q : AllDisjointMonotonicCyclePairs n × Equiv.Perm (InteriorEdge (n + n)),
    (linkingNumber q.2 (pairLeftCycle hn q.1) (pairRightCycle hn q.1) : ℚ) ^ 2) /
  (Fintype.card (AllDisjointMonotonicCyclePairs n ×
    Equiv.Perm (InteriorEdge (n + n))) : ℚ)

/-- Definitional formula for `empiricalTotalMeanSqLinking`. -/
theorem empiricalTotalMeanSqLinking_def (n : ℕ) (hn : 3 ≤ n) :
    empiricalTotalMeanSqLinking n hn =
      (∑ q : AllDisjointMonotonicCyclePairs n × Equiv.Perm (InteriorEdge (n + n)),
        (linkingNumber q.2 (pairLeftCycle hn q.1) (pairRightCycle hn q.1) : ℚ) ^ 2) /
      (Fintype.card (AllDisjointMonotonicCyclePairs n ×
        Equiv.Perm (InteriorEdge (n + n))) : ℚ) := rfl

/-- **Theorem 11**: the direct book-embedding overall mean squared
linking number `empiricalTotalMeanSqLinking n hn` equals `totalMeanSquaredLinking n`. -/
theorem empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking (n : ℕ) (hn : 3 ≤ n) :
    empiricalTotalMeanSqLinking n hn = totalMeanSquaredLinking n := by
  classical
  rw [empiricalTotalMeanSqLinking_def, totalMeanSquaredLinking_def, Fintype.sum_prod_type]
  have hinner :
      (∑ p : AllDisjointMonotonicCyclePairs n,
        ∑ σ : Equiv.Perm (InteriorEdge (n + n)),
          (linkingNumber σ (pairLeftCycle hn p) (pairRightCycle hn p) : ℚ) ^ 2) =
      (∑ p : AllDisjointMonotonicCyclePairs n,
        meanSquaredLinkingOfInteriorEdges (pairEdgeCount p)) *
      (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hemp := empiricalMeanSqLinking_eq_meanSquaredLinkingOfInteriorEdges
      (pairCycles_disjoint hn p)
      (Or.inl (pairCycles_isStrictlyIncreasing hn p).1)
      (Or.inl (pairCycles_isStrictlyIncreasing hn p).2)
    rw [empiricalMeanSqLinking_def, pairLeftCycle_interiorEdgeCount_eq_pairEdgeCount hn p] at hemp
    have hperm_ne : (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rwa [div_eq_iff hperm_ne] at hemp
  rw [hinner, Fintype.card_prod, Nat.cast_mul, card_allDisjointMonotonicCyclePairs hn]
  have hperm_ne : (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ hperm_ne]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := pairEdgeCount) (t := Finset.Icc 1 n) (fun p _ ↦ pairEdgeCount_mem_Icc hn p)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hconst : ∀ p ∈ Finset.univ.filter
      (fun p : AllDisjointMonotonicCyclePairs n ↦ pairEdgeCount p = i),
      meanSquaredLinkingOfInteriorEdges (pairEdgeCount p) =
      meanSquaredLinkingOfInteriorEdges i := fun p hp ↦ by
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_pairEdgeCount_eq, nsmul_eq_mul,
    card_disjointMonotonicCyclePairEq hn hi.1 hi.2, Nat.cast_mul]

/-- Closed-form Vandermonde evaluation of `empiricalTotalMeanSqLinking n hn` for `3 ≤ n`
(Theorem 11, ). -/
theorem empiricalTotalMeanSqLinking_eq {n : ℕ} (hn : 3 ≤ n) :
    empiricalTotalMeanSqLinking n hn =
      ((n : ℚ) / 6) * (((n : ℚ) / (2 * n - 1)) - 1 / ((2 * n - 1).choose (n - 1) : ℚ)) := by
  rw [empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking, totalMeanSquaredLinking_eq hn]

/-- Sharp two-sided bounds $\frac{n}{12} \le \mathrm{empiricalTotalMeanSqLinking}(n) \le
\frac{n}{6}$ for all `3 ≤ n` (Theorem 11). -/
theorem empiricalTotalMeanSqLinking_bounds {n : ℕ} (hn : 3 ≤ n) :
    (n : ℚ) / 12 ≤ empiricalTotalMeanSqLinking n hn ∧
      empiricalTotalMeanSqLinking n hn ≤ (n : ℚ) / 6 := by
  rw [empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking]
  exact totalMeanSquaredLinking_bounds hn

/-- Asymptotic $\Theta(n)$ growth of `empiricalTotalMeanSqLinking` (Theorem 11). -/
theorem empiricalTotalMeanSqLinking_isTheta :
    ∃ (a A : ℚ) (N : ℕ), 0 < a ∧ 0 < A ∧
      ∀ (n : ℕ) (hn : 3 ≤ n), N < n →
        a * (n : ℚ) ≤ empiricalTotalMeanSqLinking n hn ∧
          empiricalTotalMeanSqLinking n hn ≤ A * (n : ℚ) := by
  refine ⟨1 / 12, 1 / 6, 2, by norm_num, by norm_num, fun n hn _ ↦ ?_⟩
  rw [empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking]
  have ⟨hlo, hhi⟩ := totalMeanSquaredLinking_bounds hn
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic slope (`rev4.tex` lines 1007–1010): `empiricalTotalMeanSqLinking n hn / n → 1 / 12`
as `n → ∞`. -/
theorem tendsto_empiricalTotalMeanSqLinking_div :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 3 ≤ n then (empiricalTotalMeanSqLinking n hn : ℝ) / (n : ℝ) else 0)
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  refine tendsto_totalMeanSquaredLinking_div.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
  dsimp only
  rw [dite_eq_left hn, empiricalTotalMeanSqLinking_eq_totalMeanSquaredLinking]

end OverallEmpiricalExpectations

/-! ### Table 2 row `i = 5`, boundary counterexamples, and non-vacuity witnesses -/

section TableAndBoundaryCases

/-- Table 2 (, `rev4.tex` line 610),
row $i = 5$: $A(9, \ell + 4) = (1, 502, 14608, 88234, 156190, 88234, 14608, 502, 1)$ for
$\ell \in \{-4, \dots, 4\}$. -/
theorem eulerianLinkingCount_row_five :
    eulerianLinkingCount 5 (-4) = 1 ∧ eulerianLinkingCount 5 (-3) = 502 ∧
      eulerianLinkingCount 5 (-2) = 14608 ∧ eulerianLinkingCount 5 (-1) = 88234 ∧
      eulerianLinkingCount 5 0 = 156190 ∧ eulerianLinkingCount 5 1 = 88234 ∧
      eulerianLinkingCount 5 2 = 14608 ∧ eulerianLinkingCount 5 3 = 502 ∧
      eulerianLinkingCount 5 4 = 1 := by
  simp only [eulerianLinkingCount_def]; norm_num
  simp only [Nat.eulerianNumber_zero_zero, Nat.eulerianNumber_zero_succ,
    Nat.eulerianNumber_succ_zero, Nat.eulerianNumber_succ_succ]; norm_num

private def witnessCycleZeroOneTwo : OrientedCycle (3 + 3) 3 where
  verts r := ⟨r.val, by omega⟩
  three_le := le_rfl
  injective r₁ r₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private def witnessCycleThreeFourFive : OrientedCycle (3 + 3) 3 where
  verts s := ⟨s.val + 3, by omega⟩
  three_le := le_rfl
  injective s₁ s₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private lemma disjoint_witnessZeroOneTwo_threeFourFive :
    DisjointCycles witnessCycleZeroOneTwo witnessCycleThreeFourFive := by
  rw [disjointCycles_iff, Set.disjoint_left]
  rintro x ⟨r, rfl⟩ ⟨s, hs⟩
  have hv := congrArg Fin.val hs
  dsimp [witnessCycleZeroOneTwo, witnessCycleThreeFourFive] at hv
  omega

private lemma isMonotonic_witnessZeroOneTwo : witnessCycleZeroOneTwo.IsMonotonic :=
  OrientedCycle.isMonotonic_of_three witnessCycleZeroOneTwo

private lemma isMonotonic_witnessThreeFourFive : witnessCycleThreeFourFive.IsMonotonic :=
  OrientedCycle.isMonotonic_of_three witnessCycleThreeFourFive

attribute [local instance] instDecidableIsInteriorEdge

private lemma interiorEdgeCount_witnessZeroOneTwo :
    witnessCycleZeroOneTwo.interiorEdgeCount = 1 := by
  rw [OrientedCycle.interiorEdgeCount_eq_card_filter]
  decide

/-- **Boundary counterexample (Lemma 4, )**: refutes the unqualified
claim that two disjoint monotonic cycles in $K_{m+n}$ with $i$ interior edges each always have
$2i$ crossings; for $P = (v_1, v_2, v_3)$ and $Q = (v_4, v_5, v_6)$ in $K_6$, $i = 1$ while
`crossingCount P Q = 0 ≠ 2`. -/
theorem lemma4_counterexample :
    ¬ ∀ (m n : ℕ) (P : OrientedCycle (m + n) m) (Q : OrientedCycle (m + n) n),
      DisjointCycles P Q → P.IsMonotonic → Q.IsMonotonic →
      crossingCount P Q = 2 * P.interiorEdgeCount := by
  intro hall
  have h := hall 3 3 witnessCycleZeroOneTwo witnessCycleThreeFourFive
    disjoint_witnessZeroOneTwo_threeFourFive isMonotonic_witnessZeroOneTwo
    isMonotonic_witnessThreeFourFive
  have h0 := crossingCount_eq_zero_of_one disjoint_witnessZeroOneTwo_threeFourFive
    isMonotonic_witnessZeroOneTwo isMonotonic_witnessThreeFourFive
    interiorEdgeCount_witnessZeroOneTwo
  rw [h0, interiorEdgeCount_witnessZeroOneTwo] at h
  omega

/-- **Boundary counterexample (Theorem 10, )**: refutes the
unqualified claim that $\mathbb{E}[\ell(P \cup Q)^2] = i / 6$ for all disjoint monotonic
$n$-cycles in $K_{2n}$; for $P = (v_1, v_2, v_3)$ and $Q = (v_4, v_5, v_6)$ in $K_6$, $i = 1$
while `empiricalMeanSqLinking P Q = 0 ≠ 1 / 6`. -/
theorem theorem10_counterexample :
    ¬ ∀ (n : ℕ) (P Q : OrientedCycle (n + n) n),
      DisjointCycles P Q → P.IsMonotonic → Q.IsMonotonic →
      empiricalMeanSqLinking P Q = (P.interiorEdgeCount : ℚ) / 6 := by
  intro hall
  have h := hall 3 witnessCycleZeroOneTwo witnessCycleThreeFourFive
    disjoint_witnessZeroOneTwo_threeFourFive isMonotonic_witnessZeroOneTwo
    isMonotonic_witnessThreeFourFive
  have h0 := empiricalMeanSqLinking_one disjoint_witnessZeroOneTwo_threeFourFive
    isMonotonic_witnessZeroOneTwo isMonotonic_witnessThreeFourFive
    interiorEdgeCount_witnessZeroOneTwo
  rw [h0, interiorEdgeCount_witnessZeroOneTwo] at h
  norm_num at h

private def witnessEvenCycle : OrientedCycle (3 + 3) 3 where
  verts r := ⟨2 * r.val, by omega⟩
  three_le := le_rfl
  injective r₁ r₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private def witnessOddCycle : OrientedCycle (3 + 3) 3 where
  verts s := ⟨2 * s.val + 1, by omega⟩
  three_le := le_rfl
  injective s₁ s₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Non-degenerate existence witness for `m, n ≥ 3` (`m = 3, n = 3` in $K_6$) of two
vertex-disjoint monotonic cycles with at least `2` interior edges (`P = (v_1, v_3, v_5)`,
`Q = (v_2, v_4, v_6)` having `3` interior edges each). -/
theorem exists_disjoint_monotonic_cycles_two_le_interior :
    ∃ (m n : ℕ) (P : OrientedCycle (m + n) m) (Q : OrientedCycle (m + n) n),
      3 ≤ m ∧ 3 ≤ n ∧ DisjointCycles P Q ∧ P.IsMonotonic ∧ Q.IsMonotonic ∧
        2 ≤ P.interiorEdgeCount := by
  refine ⟨3, 3, witnessEvenCycle, witnessOddCycle, le_rfl, le_rfl, ?_,
    OrientedCycle.isMonotonic_of_three _, OrientedCycle.isMonotonic_of_three _, ?_⟩
  · rw [disjointCycles_iff, Set.disjoint_left]
    rintro x ⟨r, rfl⟩ ⟨s, hs⟩
    have hv := congrArg Fin.val hs
    dsimp [witnessEvenCycle, witnessOddCycle] at hv
    omega
  · rw [OrientedCycle.interiorEdgeCount_eq_card_filter]
    decide

end TableAndBoundaryCases

end Papers.arxiv_2301_02082
