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

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Papers.arxiv_2301_02082.BookEmbedding

/-!
# Interior Edges and Crossings of Disjoint Monotonic Cycles

This module formalizes Lemma 4 of `arXiv:2301.02082`.

## Main declarations

- `boundaryTransitionCount`: number of clockwise boundary exits `x ∈ S` with `cycNext N x ∉ S`
  of a vertex subset `S : Finset (Fin N)`.
- `interiorEdgeCount_eq_boundaryTransitionCount`: any monotonic oriented `k`-cycle has
  `interiorEdgeCount` equal to `boundaryTransitionCount N` of its vertex set.
- `orientedCycle_interiorEdgeCount_eq`: **Lemma 4 (first part)** — two disjoint monotonic
  cycles of lengths $m, n \ge 3$ in $K_{m+n}$ have the same number $i$ of interior edges
  ($1 \le i \le \min(m, n)$).
- `crossingCount_eq_two_mul_of_two_le`, `crossingCount_eq_zero_of_one`: **Lemma 4 (second
  part)** — the number of crossings between two disjoint monotonic cycles in $K_{m+n}$ equals
  $2i$ when $i \ge 2$ and $0$ when $i = 1$.

## Source correspondence

- Section 4, Lemma 4 (, `rev4.tex` lines 342–360).

## Formalization notes

- Lemma 4: the source states that the equal number $i$ of
  interior edges of two disjoint monotonic cycles in $K_{m+n}$ is half the number of crossings
  between them, omitting $i \ge 2$. When $i = 1$ (e.g. $P = (v_1, v_2, v_3)$ and
  $Q = (v_4, v_5, v_6)$ in $K_6$), both cycles have $1$ interior edge and $0$ crossings
  (`crossingCount_eq_zero_of_one`). See `Papers/arxiv_2301_02082/README.md` (`## Formalization
  Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

section Helpers

/-- Shifting `x` clockwise by `cycDist N x y` reaches `y`. -/
theorem cycShift_cycDist {N : ℕ} (x y : Fin N) :
    cycShift N x (cycDist N x y) = y := by
  apply Fin.ext
  rw [cycShift_def, cycDist_def]
  dsimp only
  have hx := x.isLt; have hy := y.isLt
  by_cases hle : x.val ≤ y.val
  · have e1 : y.val + N - x.val = (y.val - x.val) + N := by omega
    have hlt1 : y.val - x.val < N := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have e2 : x.val + (y.val - x.val) = y.val := by omega
    rw [e2, Nat.mod_eq_of_lt hy]
  · have hlt1 : y.val + N - x.val < N := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have e2 : x.val + (y.val + N - x.val) = y.val + N := by omega
    rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- `cycDist N x y = 1` if and only if `y = cycNext N x` (for `2 ≤ N`). -/
theorem cycDist_eq_one_iff {N : ℕ} (hN : 2 ≤ N) (x y : Fin N) :
    cycDist N x y = 1 ↔ y = cycNext N x := by
  constructor
  · intro h
    have hshift := cycShift_cycDist x y
    rw [h] at hshift
    apply Fin.ext
    simpa [cycShift_def, cycNext_def] using congrArg Fin.val hshift.symm
  · rintro rfl
    exact cycDist_cycNext hN x

end Helpers

/-! ### Boundary transitions and interior edge count of monotonic cycles -/

section BoundaryTransitions

/-- Number of clockwise boundary transitions `x ∈ S` with `cycNext N x ∉ S`. -/
noncomputable def boundaryTransitionCount (N : ℕ) (S : Finset (Fin N)) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S).card

/-- For any vertex subset `S : Finset (Fin N)`, clockwise exits from `S` equal clockwise
entries into `S`, so `boundaryTransitionCount N (univ \ S) = boundaryTransitionCount N S`. -/
theorem boundaryTransitionCount_compl (N : ℕ) (S : Finset (Fin N)) :
    boundaryTransitionCount N (Finset.univ \ S) = boundaryTransitionCount N S := by
  classical
  dsimp only [boundaryTransitionCount]
  have h1 : S.card =
      (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∈ S).card +
      (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S).card := by
    have hpart : S =
        (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∈ S) ∪
        (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx1 : x ∈ S <;> by_cases hx2 : cycNext N x ∈ S <;> simp [hx1, hx2]
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∈ S)
        (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∉ S) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2.2 h1.2
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have h2 : (Finset.univ.filter fun x : Fin N ↦ cycNext N x ∈ S).card =
      (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∈ S).card +
      (Finset.univ.filter fun x : Fin N ↦ x ∉ S ∧ cycNext N x ∈ S).card := by
    have hpart : (Finset.univ.filter fun x : Fin N ↦ cycNext N x ∈ S) =
        (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∈ S) ∪
        (Finset.univ.filter fun x : Fin N ↦ x ∉ S ∧ cycNext N x ∈ S) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx1 : x ∈ S <;> by_cases hx2 : cycNext N x ∈ S <;> simp [hx1, hx2]
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin N ↦ x ∈ S ∧ cycNext N x ∈ S)
        (Finset.univ.filter fun x : Fin N ↦ x ∉ S ∧ cycNext N x ∈ S) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2.1 h1.1
    rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hbij : (Finset.univ.filter fun x : Fin N ↦ cycNext N x ∈ S).card = S.card := by
    refine Finset.card_bij (fun (x : Fin N) _ ↦ cycNext N x) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq; exact cycNext_injective N heq
    · intro y hy
      exact ⟨cycPrev N y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
        cycNext_cycPrev y⟩
  have hcompl :
      (Finset.univ.filter fun x : Fin N ↦ x ∈ Finset.univ \ S ∧ cycNext N x ∉ Finset.univ \ S) =
      (Finset.univ.filter fun x : Fin N ↦ x ∉ S ∧ cycNext N x ∈ S) := by
    ext x; simp
  rw [hcompl]
  omega

/-- For a strictly increasing cycle `C`, no vertex of `C` lies strictly inside the clockwise open
arc spanned by any directed edge `(C.verts r, C.verts (cycNext k r))`. -/
theorem not_mem_openArc_of_isStrictlyIncreasing {N k : ℕ} {C : OrientedCycle N k}
    (hinc : C.IsStrictlyIncreasing) (r q : Fin k) :
    ¬ (0 < cycDist N (C.verts r) (C.verts q) ∧
       cycDist N (C.verts r) (C.verts q) < cycDist N (C.verts r) (C.verts (cycNext k r))) := by
  rcases hinc with ⟨s, hs⟩
  have hk := C.three_le
  have hmono : ∀ (i j : ℕ), i ≤ j → j < k →
      (C.verts (cycShift k s i)).val ≤ (C.verts (cycShift k s j)).val := by
    intro i j hij hj
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ j ih =>
      by_cases heq : i = j + 1
      · subst heq; exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (le_of_lt (hs ⟨j, by omega⟩))
  have hex : ∀ u : Fin k, ∃ j : ℕ, j < k ∧ cycShift k s j = u := by
    intro u
    have hu := u.isLt; have hs_lt := s.isLt
    refine ⟨(u.val + k - s.val) % k, Nat.mod_lt _ (by omega), ?_⟩
    apply Fin.ext
    rw [cycShift_def]
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : s.val + (u.val + k - s.val) = u.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  rcases hex r with ⟨jr, hjr, rfl⟩
  rcases hex q with ⟨jq, hjq, rfl⟩
  have hnext : cycNext k (cycShift k s jr) = cycShift k s (jr + 1) := (cycShift_succ s jr).symm
  rw [hnext, cycDist_def, cycDist_def]
  have hv_jr := (C.verts (cycShift k s jr)).isLt
  have hv_jq := (C.verts (cycShift k s jq)).isLt
  by_cases hlast : jr + 1 = k
  · have hwrap : cycShift k s (jr + 1) = cycShift k s 0 := by
      rw [hlast]; apply Fin.ext; simp [cycShift_def, Nat.mod_eq_of_lt s.isLt]
    rw [hwrap]
    have hv_0 := (C.verts (cycShift k s 0)).isLt
    have h0_le_jq : (C.verts (cycShift k s 0)).val ≤ (C.verts (cycShift k s jq)).val :=
      hmono 0 jq (Nat.zero_le _) hjq
    have hjq_le_jr : (C.verts (cycShift k s jq)).val ≤ (C.verts (cycShift k s jr)).val :=
      hmono jq jr (by omega) hjr
    by_cases hjeq : jq = jr
    · subst hjeq; simp
    · have hjq_lt_jr : (C.verts (cycShift k s jq)).val < (C.verts (cycShift k s jr)).val :=
        lt_of_le_of_ne hjq_le_jr fun h ↦ by
          have := C.injective (Fin.ext h)
          have hval : (s.val + jq) % k = (s.val + jr) % k := congrArg Fin.val this
          have hs_lt := s.isLt
          by_cases ha : s.val + jq < k <;> by_cases hb : s.val + jr < k
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
          · have : s.val + jr = (s.val + jr - k) + k := by omega
            rw [Nat.mod_eq_of_lt ha, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
            omega
          · have : s.val + jq = (s.val + jq - k) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hval
            omega
          · have ha' : s.val + jq = (s.val + jq - k) + k := by omega
            have hb' : s.val + jr = (s.val + jr - k) + k := by omega
            rw [ha', hb', Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            omega
      have h1 : (C.verts (cycShift k s jq)).val + N - (C.verts (cycShift k s jr)).val < N := by
        omega
      have h2 : (C.verts (cycShift k s 0)).val + N - (C.verts (cycShift k s jr)).val < N := by
        omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      omega
  · have hstep_lt : (C.verts (cycShift k s jr)).val < (C.verts (cycShift k s (jr + 1))).val :=
      hs ⟨jr, by omega⟩
    have hv_next := (C.verts (cycShift k s (jr + 1))).isLt
    have h2 : (C.verts (cycShift k s (jr + 1))).val + N - (C.verts (cycShift k s jr)).val =
        ((C.verts (cycShift k s (jr + 1))).val - (C.verts (cycShift k s jr)).val) + N := by omega
    have hlt2 : (C.verts (cycShift k s (jr + 1))).val - (C.verts (cycShift k s jr)).val < N := by
      omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    by_cases hgt : jr < jq
    · have hge : (C.verts (cycShift k s (jr + 1))).val ≤ (C.verts (cycShift k s jq)).val :=
        hmono (jr + 1) jq (by omega) hjq
      have h1 : (C.verts (cycShift k s jq)).val + N - (C.verts (cycShift k s jr)).val =
          ((C.verts (cycShift k s jq)).val - (C.verts (cycShift k s jr)).val) + N := by omega
      have hlt1 : (C.verts (cycShift k s jq)).val - (C.verts (cycShift k s jr)).val < N := by
        omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
      omega
    · by_cases hjeq : jq = jr
      · subst hjeq; simp
      · have hjq_lt_jr : (C.verts (cycShift k s jq)).val < (C.verts (cycShift k s jr)).val :=
          lt_of_le_of_ne (hmono jq jr (by omega) hjr) fun h ↦ by
            have := C.injective (Fin.ext h)
            have hval : (s.val + jq) % k = (s.val + jr) % k := congrArg Fin.val this
            have hs_lt := s.isLt
            by_cases ha : s.val + jq < k <;> by_cases hb : s.val + jr < k
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
            · have : s.val + jr = (s.val + jr - k) + k := by omega
              rw [Nat.mod_eq_of_lt ha, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              omega
            · have : s.val + jq = (s.val + jq - k) + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hval
              omega
            · have ha' : s.val + jq = (s.val + jq - k) + k := by omega
              have hb' : s.val + jr = (s.val + jr - k) + k := by omega
              rw [ha', hb', Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
              omega
        have h1 : (C.verts (cycShift k s jq)).val + N - (C.verts (cycShift k s jr)).val < N := by
          omega
        rw [Nat.mod_eq_of_lt h1]
        omega

/-- For any strictly increasing cycle `C` (`3 ≤ k ≤ N`), its `interiorEdgeCount` equals
`boundaryTransitionCount N (Finset.univ.image C.verts)`. -/
theorem interiorEdgeCount_eq_boundaryTransitionCount_of_isStrictlyIncreasing
    {N k : ℕ} {C : OrientedCycle N k} (hinc : C.IsStrictlyIncreasing) :
    C.interiorEdgeCount = boundaryTransitionCount N (Finset.univ.image C.verts) := by
  classical
  have hk := C.three_le
  have hN_ge : 3 ≤ N := by
    calc 3 ≤ k := hk
      _ = (Finset.univ.image C.verts).card := by
          rw [Finset.card_image_of_injective _ C.injective, Finset.card_fin]
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  rw [C.interiorEdgeCount_eq_card_filter]
  dsimp only [boundaryTransitionCount]
  refine Finset.card_bij (fun (r : Fin k) _ ↦ C.verts r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
    have hge2 : 2 ≤ cycDist N (C.verts r) (C.verts (cycNext k r)) :=
      ((isInteriorEdge_iff_two_le_cycDist hN_ge hr.1).mp hr).1
    have hd1 : cycDist N (C.verts r) (C.verts q) = 1 := by
      rw [hq]; exact cycDist_cycNext (by omega) _
    exact not_mem_openArc_of_isStrictlyIncreasing hinc r q ⟨by omega, by omega⟩
  · intro r₁ _ r₂ _ heq
    exact C.injective heq
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases Finset.mem_image.mp hx.1 with ⟨r, _, rfl⟩
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hne : C.verts r ≠ C.verts (cycNext k r) := C.dirEdge_ne r
    refine ⟨hne, ?_⟩
    simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd]
    rintro ⟨_, h1 | h2⟩
    · have hnext_eq : C.verts (cycNext k r) = cycNext N (C.verts r) :=
        (cycDist_eq_one_iff (by omega) _ _).mp h1
      exact hx.2 (hnext_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (cycNext k r)))
    · have hdist_sum := cycDist_add_symm hne
      have hdist_fwd : cycDist N (C.verts r) (C.verts (cycNext k r)) = N - 1 := by omega
      have hother : ∃ q : Fin k, q ≠ r ∧ q ≠ cycNext k r := by
        have hcard : ({r, cycNext k r} : Finset (Fin k)).card <
            (Finset.univ : Finset (Fin k)).card := by
          calc ({r, cycNext k r} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
            _ < k := by omega
            _ = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
        rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨q, _, hq⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        exact ⟨q, hq.1, hq.2⟩
      rcases hother with ⟨q, hqr, hqn⟩
      have hd_pos : 0 < cycDist N (C.verts r) (C.verts q) :=
        cycDist_pos_iff.mpr (C.injective.ne hqr.symm)
      have hd_ne : cycDist N (C.verts r) (C.verts q) ≠ N - 1 := by
        intro heq
        have hq_eq : C.verts q = C.verts (cycNext k r) := by
          rw [← cycShift_cycDist (C.verts r) (C.verts q),
            ← cycShift_cycDist (C.verts r) (C.verts (cycNext k r)), heq, hdist_fwd]
        exact hqn (C.injective hq_eq)
      have hd_lt : cycDist N (C.verts r) (C.verts q) <
          cycDist N (C.verts r) (C.verts (cycNext k r)) := by
        have := cycDist_lt (C.verts r) (C.verts q); omega
      exact not_mem_openArc_of_isStrictlyIncreasing hinc r q ⟨hd_pos, hd_lt⟩

/-- For any monotonic cycle `C`, its `interiorEdgeCount` equals
`boundaryTransitionCount N (Finset.univ.image C.verts)`. -/
theorem interiorEdgeCount_eq_boundaryTransitionCount {N k : ℕ} {C : OrientedCycle N k}
    (hmon : C.IsMonotonic) :
    C.interiorEdgeCount = boundaryTransitionCount N (Finset.univ.image C.verts) := by
  classical
  rcases hmon with hinc | hdec
  · exact interiorEdgeCount_eq_boundaryTransitionCount_of_isStrictlyIncreasing hinc
  · rw [← C.interiorEdgeCount_reverse,
      interiorEdgeCount_eq_boundaryTransitionCount_of_isStrictlyIncreasing
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hdec)]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, OrientedCycle.reverse_verts]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r.rev, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨r.rev, by simp⟩

/-- **Lemma 4 (, equal interior edges)**: Any two vertex-disjoint
monotonic cycles `P` and `Q` of lengths `m` and `n` in $K_{m+n}$ have the same number of
interior edges, and this common count satisfies `1 ≤ i` and `i ≤ min m n`. -/
theorem orientedCycle_interiorEdgeCount_eq {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic) :
    P.interiorEdgeCount = Q.interiorEdgeCount ∧
      1 ≤ P.interiorEdgeCount ∧ P.interiorEdgeCount ≤ min m n := by
  classical
  let SP : Finset (Fin (m + n)) := Finset.univ.image P.verts
  let SQ : Finset (Fin (m + n)) := Finset.univ.image Q.verts
  have hSP_card : SP.card = m := by
    rw [Finset.card_image_of_injective _ P.injective, Finset.card_fin]
  have hSQ_card : SQ.card = n := by
    rw [Finset.card_image_of_injective _ Q.injective, Finset.card_fin]
  have hdisj_fin : Disjoint SP SQ := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    rcases Finset.mem_image.mp hxP with ⟨rp, _, rfl⟩
    rcases Finset.mem_image.mp hxQ with ⟨rq, _, hq⟩
    exact Set.disjoint_left.mp hdisj ⟨rp, rfl⟩ ⟨rq, hq⟩
  have hSQ_compl : SQ = Finset.univ \ SP := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hxQ
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj_fin hxQ⟩
    · have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SP)
      rw [Finset.card_univ, Fintype.card_fin, hSP_card] at hsub
      rw [hSQ_card]
      omega
  have hP_eq : P.interiorEdgeCount = boundaryTransitionCount (m + n) SP :=
    interiorEdgeCount_eq_boundaryTransitionCount hP
  have hQ_eq : Q.interiorEdgeCount = boundaryTransitionCount (m + n) SP := by
    rw [interiorEdgeCount_eq_boundaryTransitionCount hQ,
      show Finset.univ.image Q.verts = SQ from rfl, hSQ_compl, boundaryTransitionCount_compl]
  have hpos : 1 ≤ boundaryTransitionCount (m + n) SP := by
    by_contra h0
    have hzero :
        (Finset.univ.filter fun x : Fin (m + n) ↦ x ∈ SP ∧ cycNext (m + n) x ∉ SP).card = 0 := by
      dsimp only [boundaryTransitionCount] at h0; omega
    rw [Finset.card_eq_zero] at hzero
    have hclosed : ∀ k : ℕ, ∀ x ∈ SP, cycShift (m + n) x k ∈ SP := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx
        rw [cycShift_succ]
        by_contra hnot
        have hmem : cycShift (m + n) x k ∈
            Finset.univ.filter fun y : Fin (m + n) ↦ y ∈ SP ∧ cycNext (m + n) y ∉ SP :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ih x hx, hnot⟩
        rw [hzero] at hmem
        exact Finset.notMem_empty _ hmem
    have hP_nonempty : SP.Nonempty := by
      rw [← Finset.card_pos, hSP_card]; have := P.three_le; omega
    rcases hP_nonempty with ⟨x₀, hx₀⟩
    have hQ_nonempty : SQ.Nonempty := by
      rw [← Finset.card_pos, hSQ_card]; have := Q.three_le; omega
    rcases hQ_nonempty with ⟨y₀, hy₀⟩
    have hy_in_SP : y₀ ∈ SP := by
      rw [← cycShift_cycDist x₀ y₀]
      exact hclosed _ x₀ hx₀
    exact Finset.disjoint_left.mp hdisj_fin hy_in_SP hy₀
  have hle_m : boundaryTransitionCount (m + n) SP ≤ m := by
    calc boundaryTransitionCount (m + n) SP
        ≤ SP.card := Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2.1)
      _ = m := hSP_card
  have hle_n : boundaryTransitionCount (m + n) SP ≤ n := by
    rw [← boundaryTransitionCount_compl]
    calc boundaryTransitionCount (m + n) (Finset.univ \ SP)
        ≤ (Finset.univ \ SP).card := Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2.1)
      _ = SQ.card := by rw [← hSQ_compl]
      _ = n := hSQ_card
  refine ⟨hP_eq.trans hQ_eq.symm, ?_, ?_⟩
  · omega
  · omega

end BoundaryTransitions

/-! ### Crossing count between disjoint monotonic cycles (Lemma 4, second part) -/

section CrossingCount

/-- Number of unsigned crossings between two oriented cycles `P` and `Q` in $K_N$. -/
noncomputable def crossingCount {N m n : ℕ}
    (P : OrientedCycle N m) (Q : OrientedCycle N n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦
    CrossesPosDir N (P.dirEdge p.1).1 (P.dirEdge p.1).2
      (Q.dirEdge p.2).1 (Q.dirEdge p.2).2 ∨
    CrossesNegDir N (P.dirEdge p.1).1 (P.dirEdge p.1).2
      (Q.dirEdge p.2).1 (Q.dirEdge p.2).2).card

/-- `crossingCount` is symmetric in `P` and `Q`. -/
theorem crossingCount_symm {N m n : ℕ} (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    crossingCount P Q = crossingCount Q P := by
  classical
  dsimp only [crossingCount]
  refine Finset.card_bij (fun (p : Fin m × Fin n) _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hp.2 with h | h
    · exact Or.inr (crossesPosDir_symm.mp h)
    · exact Or.inl (crossesPosDir_symm.mpr h)
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases hq.2 with h | h
    · exact Or.inr (crossesPosDir_symm.mp h)
    · exact Or.inl (crossesPosDir_symm.mpr h)

/-- Reversing `Q` preserves `crossingCount`. -/
theorem crossingCount_reverse_right {N m n : ℕ} (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    crossingCount P Q.reverse = crossingCount P Q := by
  classical
  dsimp only [crossingCount]
  refine Finset.card_bij (fun (p : Fin m × Fin n) _ ↦ (p.1, (cycNext n p.2).rev)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hp2 := hp.2
    simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd,
      OrientedCycle.reverse_verts, cycNext_rev_cycNext] at hp2 ⊢
    rcases hp2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).1
      (cycNext_injective n (Fin.rev_injective (Prod.mk.inj h).2))
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hprev : (cycPrev n q.2.rev).rev = cycNext n q.2 := by
      rw [← rev_cycNext, Fin.rev_rev]
    refine ⟨(q.1, cycPrev n q.2.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd,
        OrientedCycle.reverse_verts, cycNext_cycPrev, Fin.rev_rev, hprev]
      rcases hq.2 with h | h
      · exact Or.inr h
      · exact Or.inl h
    · ext <;> simp

/-- Reversing `P` preserves `crossingCount`. -/
theorem crossingCount_reverse_left {N m n : ℕ} (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    crossingCount P.reverse Q = crossingCount P Q := by
  rw [crossingCount_symm, crossingCount_reverse_right, crossingCount_symm]

private lemma cycDist_step_strictMono_of_isStrictlyIncreasing {N k : ℕ} {C : OrientedCycle N k}
    (hinc : C.IsStrictlyIncreasing) (s₀ : Fin k) {j : ℕ} (hj : j + 1 < k) :
    cycDist N (C.verts s₀) (C.verts (cycShift k s₀ j)) <
      cycDist N (C.verts s₀) (C.verts (cycShift k s₀ (j + 1))) := by
  have hk := C.three_le
  have hne : cycShift k s₀ (j + 1) ≠ s₀ := by
    intro h
    have hd := cycDist_cycShift s₀ (j + 1)
    rw [h, cycDist_self, Nat.mod_eq_of_lt hj] at hd
    omega
  have hpos : 0 < cycDist N (C.verts s₀) (C.verts (cycShift k s₀ (j + 1))) :=
    cycDist_pos_iff.mpr (C.injective.ne hne.symm)
  by_contra hle
  push Not at hle
  have hne_j : cycShift k s₀ j ≠ s₀ := by
    intro h
    rw [h, cycDist_self] at hle
    omega
  have hsub := cycDist_sub_of_le (u := C.verts s₀) (w := C.verts (cycShift k s₀ (j + 1)))
    (x := C.verts (cycShift k s₀ j)) hle
  have hne_step : cycShift k s₀ j ≠ cycShift k s₀ (j + 1) := by
    intro h
    have hd1 := cycDist_cycShift s₀ j
    have hd2 := cycDist_cycShift s₀ (j + 1)
    rw [h, hd2, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)] at hd1
    omega
  have hsum := cycDist_add_symm (C.injective.ne hne_step)
  have hsum_j := cycDist_add_symm (C.injective.ne hne_j)
  have hltN := cycDist_lt (C.verts s₀) (C.verts (cycShift k s₀ j))
  have hnot := not_mem_openArc_of_isStrictlyIncreasing hinc (cycShift k s₀ j) s₀
  rw [← cycShift_succ] at hnot
  exact hnot ⟨by omega, by omega⟩

private lemma card_bool_flips_interval {n : ℕ} (hn : 3 ≤ n) (b : Fin (n + 1) → Bool)
    {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ n - 1)
    (hiff : ∀ j : Fin (n + 1), b j = true ↔ a ≤ j.val ∧ j.val ≤ c) :
    (Finset.univ.filter fun j : Fin n ↦ b j.castSucc ≠ b j.succ).card = 2 := by
  classical
  let j₁ : Fin n := ⟨a - 1, by omega⟩
  let j₂ : Fin n := ⟨c, by omega⟩
  have hne : j₁ ≠ j₂ := by
    intro h
    have := congrArg Fin.val h
    dsimp [j₁, j₂] at this
    omega
  have heq : (Finset.univ.filter fun j : Fin n ↦ b j.castSucc ≠ b j.succ) = {j₁, j₂} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hj_lt := j.isLt
    constructor
    · intro hflip
      by_cases h1 : b j.castSucc = true <;> by_cases h2 : b j.succ = true
      · rw [h1, h2] at hflip; exact absurd rfl hflip
      · have hle1 := (hiff j.castSucc).mp h1
        have hnot2 : ¬ (a ≤ j.val + 1 ∧ j.val + 1 ≤ c) := fun h ↦ h2 ((hiff j.succ).mpr h)
        simp only [Fin.val_castSucc] at hle1
        right; apply Fin.ext; dsimp [j₂]; omega
      · have hnot1 : ¬ (a ≤ j.val ∧ j.val ≤ c) := fun h ↦ h1 ((hiff j.castSucc).mpr h)
        have hle2 := (hiff j.succ).mp h2
        simp only [Fin.val_succ] at hle2
        left; apply Fin.ext; dsimp [j₁]; omega
      · have hf1 : b j.castSucc = false := Bool.eq_false_iff.mpr h1
        have hf2 : b j.succ = false := Bool.eq_false_iff.mpr h2
        rw [hf1, hf2] at hflip; exact absurd rfl hflip
    · rintro (rfl | rfl)
      · have hf1 : b j₁.castSucc = false := Bool.eq_false_iff.mpr fun h ↦ by
          have := (hiff j₁.castSucc).mp h; simp only [Fin.val_castSucc, j₁] at this; omega
        have ht2 : b j₁.succ = true := (hiff j₁.succ).mpr (by simp only [Fin.val_succ, j₁]; omega)
        rw [hf1, ht2]; decide
      · have ht1 : b j₂.castSucc = true :=
          (hiff j₂.castSucc).mpr (by simp only [Fin.val_castSucc, j₂]; omega)
        have hf2 : b j₂.succ = false := Bool.eq_false_iff.mpr fun h ↦ by
          have := (hiff j₂.succ).mp h; simp only [Fin.val_succ, j₂] at this; omega
        rw [ht1, hf2]; decide
  rw [heq, Finset.card_pair hne]

private noncomputable def rowCrossingCard {N m n : ℕ}
    (P : OrientedCycle N m) (Q : OrientedCycle N n) (r : Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Fin n ↦
    CrossesPosDir N (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2 ∨
    CrossesNegDir N (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2).card

private lemma strictlyIncreasing_rowCrossingCard {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsStrictlyIncreasing) (hQ : Q.IsStrictlyIncreasing)
    (r : Fin m) :
    rowCrossingCard P Q r =
      @ite _ (IsInteriorEdge (m + n) (P.dirEdge r).1 (P.dirEdge r).2)
        (Classical.propDecidable _) (if 2 ≤ P.interiorEdgeCount then 2 else 0) 0 := by
  classical
  dsimp only [rowCrossingCard]
  have hm := P.three_le
  have hn := Q.three_le
  by_cases hint : IsInteriorEdge (m + n) (P.dirEdge r).1 (P.dirEdge r).2
  · rw [ite_eq_left hint]
    have huv_ne : (P.dirEdge r).1 ≠ (P.dirEdge r).2 := hint.1
    have hdist_uv : 2 ≤ cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 ∧
        cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 ≤ m + n - 2 :=
      (isInteriorEdge_iff_two_le_cycDist (by omega) huv_ne).mp hint
    have hfilt_eq :
        (Finset.univ.filter fun s : Fin n ↦
          CrossesPosDir (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2 ∨
          CrossesNegDir (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2) =
        (Finset.univ.filter fun s : Fin n ↦
          InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s) ↔
            ¬ InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts (cycNext n s))) := by
      ext s
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd]
      have hsym :
          (CrossesPosDir (m + n) (P.verts r) (P.verts (cycNext m r))
            (Q.verts s) (Q.verts (cycNext n s)) ∨
          CrossesNegDir (m + n) (P.verts r) (P.verts (cycNext m r))
            (Q.verts s) (Q.verts (cycNext n s))) ↔
          (CrossesPosDir (m + n) (Q.verts s) (Q.verts (cycNext n s))
            (P.verts r) (P.verts (cycNext m r)) ∨
          CrossesNegDir (m + n) (Q.verts s) (Q.verts (cycNext n s))
            (P.verts r) (P.verts (cycNext m r))) := by
        rw [or_comm]
        exact or_congr
          (crossesPosDir_symm (u := Q.verts s) (v := Q.verts (cycNext n s))
            (w := P.verts r) (z := P.verts (cycNext m r))).symm
          (crossesPosDir_symm (u := P.verts r) (v := P.verts (cycNext m r))
            (w := Q.verts s) (z := Q.verts (cycNext n s)))
      exact hsym.trans (crosses_iff_inOpenArc_xor
        (w := P.verts r) (z := P.verts (cycNext m r))
        (u := Q.verts s) (v := Q.verts (cycNext n s))
        (fun h ↦ Set.disjoint_right.mp hdisj ⟨s, rfl⟩ ⟨r, h.symm⟩)
        (fun h ↦ Set.disjoint_right.mp hdisj ⟨s, rfl⟩ ⟨cycNext m r, h.symm⟩)
        (fun h ↦ Set.disjoint_right.mp hdisj ⟨cycNext n s, rfl⟩ ⟨r, h.symm⟩)
        (fun h ↦ Set.disjoint_right.mp hdisj ⟨cycNext n s, rfl⟩ ⟨cycNext m r, h.symm⟩))
    rw [hfilt_eq]
    have hP_step : ∀ j : ℕ, j < m - 1 →
        cycDist (m + n) (P.dirEdge r).2 (P.verts (cycShift m (cycNext m r) j)) +
          cycDist (m + n) (P.verts (cycShift m (cycNext m r) j))
            (P.verts (cycShift m (cycNext m r) (j + 1))) =
        cycDist (m + n) (P.dirEdge r).2 (P.verts (cycShift m (cycNext m r) (j + 1))) := by
      intro j hj
      simp only [OrientedCycle.dirEdge_snd]
      have hlt := cycDist_step_strictMono_of_isStrictlyIncreasing hP
        (cycNext m r) (j := j) (by omega)
      have hsub := cycDist_sub_of_le (le_of_lt hlt)
      omega
    have h_shift_next : ∀ d : ℕ, cycShift m (cycNext m r) d = cycShift m r (d + 1) := by
      intro d
      induction d with
      | zero => rw [cycShift_zero, ← zero_add 1, cycShift_succ, cycShift_zero]
      | succ d ih => rw [cycShift_succ, ih, ← cycShift_succ]
    have h_end_shift : cycShift m (cycNext m r) (m - 1) = r := by
      rw [h_shift_next]
      have : m - 1 + 1 = m := by omega
      rw [this, cycShift_self]
    have hP_bound : ∀ j : ℕ, j ≤ m - 1 →
        j ≤ cycDist (m + n) (P.dirEdge r).2 (P.verts (cycShift m (cycNext m r) j)) := by
      intro j hj
      induction j with
      | zero => simp [OrientedCycle.dirEdge_snd]
      | succ j ih =>
        have hstep := hP_step j (by omega)
        have hpos : 0 < cycDist (m + n) (P.verts (cycShift m (cycNext m r) j))
            (P.verts (cycShift m (cycNext m r) (j + 1))) := by
          rw [cycShift_succ]
          exact cycDist_pos_iff.mpr (P.dirEdge_ne _)
        have := ih (by omega)
        omega
    by_cases h2 : 2 ≤ P.interiorEdgeCount
    · rw [ite_eq_left h2]
      have hv_u_ge : m ≤ cycDist (m + n) (P.dirEdge r).2 (P.dirEdge r).1 := by
        by_contra hlt_m
        have hvu_eq : cycDist (m + n) (P.dirEdge r).2 (P.dirEdge r).1 = m - 1 := by
          have := hP_bound (m - 1) (le_refl _)
          rw [h_end_shift] at this
          change m - 1 ≤ cycDist (m + n) (P.dirEdge r).2 (P.dirEdge r).1 at this
          omega
        have hall_ext : ∀ j : ℕ, j < m - 1 →
            ¬ IsInteriorEdge (m + n) (P.dirEdge (cycShift m (cycNext m r) j)).1
              (P.dirEdge (cycShift m (cycNext m r) j)).2 := by
          intro j hj hint_j
          have hge2_j : 2 ≤ cycDist (m + n) (P.dirEdge (cycShift m (cycNext m r) j)).1
              (P.dirEdge (cycShift m (cycNext m r) j)).2 :=
            ((isInteriorEdge_iff_two_le_cycDist (by omega) hint_j.1).mp hint_j).1
          simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hge2_j
          rw [← cycShift_succ] at hge2_j
          have hchain : ∀ k : ℕ, j + 1 ≤ k → k ≤ m - 1 →
              k + 1 ≤ cycDist (m + n) (P.dirEdge r).2 (P.verts (cycShift m (cycNext m r) k)) := by
            intro k hjk hk
            induction k with
            | zero => omega
            | succ k ih =>
              have hstep := hP_step k (by omega)
              by_cases hjk_eq : j = k
              · subst hjk_eq
                have := hP_bound j (by omega)
                omega
              · have := ih (by omega) (by omega)
                have hpos : 0 < cycDist (m + n) (P.verts (cycShift m (cycNext m r) k))
                    (P.verts (cycShift m (cycNext m r) (k + 1))) := by
                  rw [cycShift_succ]
                  exact cycDist_pos_iff.mpr (P.dirEdge_ne _)
                omega
          have hfin := hchain (m - 1) (by omega) (le_refl _)
          have hm1 : m - 1 + 1 = m := by omega
          rw [h_end_shift, hm1] at hfin
          exact hlt_m hfin
        have hsub_singleton :
            (Finset.univ.filter fun q : Fin m ↦
              IsInteriorEdge (m + n) (P.dirEdge q).1 (P.dirEdge q).2) ⊆ {r} := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rw [Finset.mem_singleton]
          by_contra hqr
          have hex_j : ∃ j : ℕ, j < m - 1 ∧ cycShift m (cycNext m r) j = q := by
            have hq_lt := q.isLt; have hr_lt := r.isLt
            let d := (q.val + m - (cycNext m r).val) % m
            refine ⟨d, ?_, ?_⟩
            · have hd_lt : d < m := Nat.mod_lt _ (by omega)
              have hd_ne : d ≠ m - 1 := by
                intro heq
                apply hqr
                have hshift := cycShift_cycDist (cycNext m r) q
                change cycShift m (cycNext m r) d = q at hshift
                rw [heq, h_end_shift] at hshift
                exact hshift.symm
              omega
            · exact cycShift_cycDist (cycNext m r) q
          rcases hex_j with ⟨j, hj, rfl⟩
          exact hall_ext j hj hq
        have hcard_le : P.interiorEdgeCount ≤ 1 :=
          (Finset.card_le_card hsub_singleton).trans (Finset.card_singleton r).le
        omega
      have huv_le_n : cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 ≤ n := by
        have := cycDist_add_symm huv_ne
        omega
      have hex_out : ∃ s_out : Fin n,
          ¬ InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s_out) := by
        by_contra hall_in
        push Not at hall_in
        have himg_sub : (Finset.univ.image Q.verts) ⊆
            (Finset.Ioo 0 (cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2)).image
              (cycShift (m + n) (P.dirEdge r).1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
          rcases hall_in s with ⟨h1, h2⟩
          exact Finset.mem_image.mpr
            ⟨cycDist (m + n) (P.dirEdge r).1 (Q.verts s),
              Finset.mem_Ioo.mpr ⟨h1, h2⟩, cycShift_cycDist _ _⟩
        have hcard1 : (Finset.univ.image Q.verts).card = n := by
          rw [Finset.card_image_of_injective _ Q.injective, Finset.card_fin]
        have hcard2 :
            ((Finset.Ioo 0 (cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2)).image
              (cycShift (m + n) (P.dirEdge r).1)).card ≤
            cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 - 1 := by
          calc ((Finset.Ioo 0 (cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2)).image
                  (cycShift (m + n) (P.dirEdge r).1)).card
              ≤ (Finset.Ioo 0 (cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2)).card :=
                Finset.card_image_le
            _ = cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 - 1 := by simp [Nat.card_Ioo]
        have := Finset.card_le_card himg_sub
        omega
      have hex_in : ∃ s_in : Fin n,
          InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s_in) := by
        let x₁ := cycNext (m + n) (P.dirEdge r).1
        have hx₁_arc : InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 x₁ := by
          rw [inOpenArc_iff]; dsimp only [x₁]
          rw [cycDist_cycNext (by omega)]
          omega
        have hx₁_notP : x₁ ∉ Finset.univ.image P.verts := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
          rw [← hq] at hx₁_arc
          exact not_mem_openArc_of_isStrictlyIncreasing hP r q hx₁_arc
        have hx₁_inQ : x₁ ∈ Finset.univ.image Q.verts := by
          have hsub : (Finset.univ.image P.verts) ∪ (Finset.univ.image Q.verts) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            by_cases hp : x ∈ Finset.univ.image P.verts
            · exact Or.inl hp
            · right
              by_contra hq
              have hcard_le :
                  ((Finset.univ.image P.verts) ∪ (Finset.univ.image Q.verts)).card ≤
                    ((Finset.univ : Finset (Fin (m + n))).erase x).card :=
                Finset.card_le_card fun y hy ↦ Finset.mem_erase.mpr
                  ⟨fun hyx ↦ by
                    subst hyx; rcases Finset.mem_union.mp hy with h | h <;> contradiction,
                    Finset.mem_univ y⟩
              have hdisj_img :
                  Disjoint (Finset.univ.image P.verts) (Finset.univ.image Q.verts) := by
                rw [Finset.disjoint_left]
                intro y hy1 hy2
                rcases Finset.mem_image.mp hy1 with ⟨rp, _, rfl⟩
                rcases Finset.mem_image.mp hy2 with ⟨rq, _, hq⟩
                exact Set.disjoint_left.mp hdisj ⟨rp, rfl⟩ ⟨rq, hq⟩
              rw [Finset.card_union_of_disjoint hdisj_img,
                Finset.card_image_of_injective _ P.injective,
                Finset.card_image_of_injective _ Q.injective,
                Finset.card_fin, Finset.card_fin, Finset.card_erase_of_mem (Finset.mem_univ x),
                Finset.card_univ, Fintype.card_fin] at hcard_le
              omega
          have := hsub ▸ Finset.mem_univ x₁
          rcases Finset.mem_union.mp this with h | h
          · exact absurd h hx₁_notP
          · exact h
        rcases Finset.mem_image.mp hx₁_inQ with ⟨s_in, _, hs_in⟩
        exact ⟨s_in, hs_in ▸ hx₁_arc⟩
      rcases hex_out with ⟨s_out, hs_out⟩
      rcases hex_in with ⟨s_in, hs_in⟩
      have hw₀_u : Q.verts s_out ≠ (P.dirEdge r).1 :=
        fun h ↦ Set.disjoint_right.mp hdisj ⟨s_out, rfl⟩ ⟨r, h.symm⟩
      have hw₀_v : Q.verts s_out ≠ (P.dirEdge r).2 :=
        fun h ↦ Set.disjoint_right.mp hdisj ⟨s_out, rfl⟩ ⟨cycNext m r, h.symm⟩
      have hu_lt_v : cycDist (m + n) (Q.verts s_out) (P.dirEdge r).1 <
          cycDist (m + n) (Q.verts s_out) (P.dirEdge r).2 := by
        have hpos_u : 0 < cycDist (m + n) (Q.verts s_out) (P.dirEdge r).1 :=
          cycDist_pos_iff.mpr hw₀_u
        have hpos_v : 0 < cycDist (m + n) (Q.verts s_out) (P.dirEdge r).2 :=
          cycDist_pos_iff.mpr hw₀_v
        by_contra hle
        push Not at hle
        have hsub := cycDist_sub_of_le (u := Q.verts s_out)
          (w := (P.dirEdge r).2) (x := (P.dirEdge r).1) hle
        have hsum1 := cycDist_add_symm huv_ne
        have hsum2 := cycDist_add_symm hw₀_u
        have hltN := cycDist_lt (Q.verts s_out) (P.dirEdge r).1
        apply hs_out
        rw [inOpenArc_iff]
        omega
      have huv_sub : cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 =
          cycDist (m + n) (Q.verts s_out) (P.dirEdge r).2 -
          cycDist (m + n) (Q.verts s_out) (P.dirEdge r).1 :=
        cycDist_sub_of_le (le_of_lt hu_lt_v)
      let b : Fin (n + 1) → Bool := fun j ↦
        decide (InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2
          (Q.verts (cycShift n s_out j.val)))
      have hb_iff_dist : ∀ j : Fin (n + 1), b j = true ↔
          cycDist (m + n) (Q.verts s_out) (P.dirEdge r).1 <
            cycDist (m + n) (Q.verts s_out) (Q.verts (cycShift n s_out j.val)) ∧
          cycDist (m + n) (Q.verts s_out) (Q.verts (cycShift n s_out j.val)) <
            cycDist (m + n) (Q.verts s_out) (P.dirEdge r).2 := by
        intro j
        dsimp only [b]
        rw [decide_eq_true_eq, inOpenArc_iff]
        rw [huv_sub]
        have hxu : Q.verts (cycShift n s_out j.val) ≠ (P.dirEdge r).1 :=
          fun h ↦ Set.disjoint_right.mp hdisj ⟨_, rfl⟩ ⟨r, h.symm⟩
        have hxv : Q.verts (cycShift n s_out j.val) ≠ (P.dirEdge r).2 :=
          fun h ↦ Set.disjoint_right.mp hdisj ⟨_, rfl⟩ ⟨cycNext m r, h.symm⟩
        by_cases hwx : Q.verts s_out = Q.verts (cycShift n s_out j.val)
        · rw [← hwx, cycDist_self]
          constructor
          · intro h; rw [← huv_sub] at h; exact absurd h hs_out
          · intro h; omega
        · have hpos_x : 0 < cycDist (m + n) (Q.verts s_out) (Q.verts (cycShift n s_out j.val)) :=
            cycDist_pos_iff.mpr hwx
          by_cases hle_ux : cycDist (m + n) (Q.verts s_out) (P.dirEdge r).1 ≤
              cycDist (m + n) (Q.verts s_out) (Q.verts (cycShift n s_out j.val))
          · have hsub1 := cycDist_sub_of_le (u := Q.verts s_out)
              (w := (P.dirEdge r).1) (x := Q.verts (cycShift n s_out j.val)) hle_ux
            have hlt_x := cycDist_lt (Q.verts s_out) (Q.verts (cycShift n s_out j.val))
            omega
          · push Not at hle_ux
            have hsub2 := cycDist_sub_of_le (u := Q.verts s_out)
              (w := Q.verts (cycShift n s_out j.val)) (x := (P.dirEdge r).1) (le_of_lt hle_ux)
            have hsum_ux := cycDist_add_symm hxu
            have hsum_wu := cycDist_add_symm hw₀_u
            have hlt_v := cycDist_lt (Q.verts s_out) (P.dirEdge r).2
            omega
      have hb0 : b 0 = false := Bool.eq_false_iff.mpr fun h ↦ hs_out (by simpa [b] using h)
      have hbn : b (Fin.last n) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hs_out (by simpa [b] using h)
      have h_in_idx : ∃ j₀ : Fin (n + 1), 1 ≤ j₀.val ∧ j₀.val ≤ n - 1 ∧ b j₀ = true := by
        have hs_in_lt := s_in.isLt; have hs_out_lt := s_out.isLt
        let d := (s_in.val + n - s_out.val) % n
        have hd_lt : d < n := Nat.mod_lt _ (by omega)
        have hd_ne0 : d ≠ 0 := by
          intro h0
          have hsh := cycShift_cycDist s_out s_in
          change cycShift n s_out d = s_in at hsh
          rw [h0, cycShift_zero] at hsh
          subst hsh
          exact hs_out hs_in
        have hd_lt' : (s_in.val + n - s_out.val) % n < n := hd_lt
        have hd_ne0' : (s_in.val + n - s_out.val) % n ≠ 0 := hd_ne0
        refine ⟨⟨d, by dsimp only [d]; omega⟩, by dsimp only [d]; omega,
          by dsimp only [d]; omega, ?_⟩
        dsimp only [b]
        have hsh : cycShift n s_out d = s_in := cycShift_cycDist s_out s_in
        rw [hsh]
        exact decide_eq_true hs_in
      rcases h_in_idx with ⟨j₀, hj₀_ge, hj₀_le, hj₀_true⟩
      let S_true := Finset.univ.filter fun j : Fin (n + 1) ↦ b j = true
      have hS_ne : S_true.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_true⟩⟩
      set a_fin := S_true.min' hS_ne
      set c_fin := S_true.max' hS_ne
      have ha_lt_succ : a_fin.val < n + 1 := a_fin.isLt
      have hc_lt_succ : c_fin.val < n + 1 := c_fin.isLt
      have ha_true : b a_fin = true := (Finset.mem_filter.mp (Finset.min'_mem S_true hS_ne)).2
      have hc_true : b c_fin = true := (Finset.mem_filter.mp (Finset.max'_mem S_true hS_ne)).2
      have ha_ge1 : 1 ≤ a_fin.val := by
        by_contra h0
        have ha0 : a_fin = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [ha0, hb0] at ha_true; cases ha_true
      have hc_le : c_fin.val ≤ n - 1 := by
        by_contra hgt
        have hc_last : c_fin = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hc_last, hbn] at hc_true; cases hc_true
      have hac : a_fin.val ≤ c_fin.val :=
        Finset.min'_le S_true c_fin (Finset.max'_mem S_true hS_ne)
      have hmono_Q : ∀ i j : ℕ, i ≤ j → j < n →
          cycDist (m + n) (Q.verts s_out) (Q.verts (cycShift n s_out i)) ≤
            cycDist (m + n) (Q.verts s_out) (Q.verts (cycShift n s_out j)) := by
        intro i j hij hj
        induction j with
        | zero => simp [show i = 0 by omega]
        | succ j ih =>
          by_cases heq : i = j + 1
          · rw [heq]
          · exact le_trans (ih (by omega) (by omega))
              (le_of_lt (cycDist_step_strictMono_of_isStrictlyIncreasing hQ
                s_out (j := j) (by omega)))
      have hinterval : ∀ j : Fin (n + 1), b j = true ↔ a_fin.val ≤ j.val ∧ j.val ≤ c_fin.val := by
        intro j
        constructor
        · intro hj
          have hmem : j ∈ S_true := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          exact ⟨Finset.min'_le S_true j hmem, Finset.le_max' S_true j hmem⟩
        · rintro ⟨h1, h2⟩
          have hj_lt : j.val < n := by omega
          have hc_lt : c_fin.val < n := by omega
          have ha_lt : a_fin.val < n := by omega
          have hda := (hb_iff_dist a_fin).mp ha_true
          have hdc := (hb_iff_dist c_fin).mp hc_true
          have hle1 := hmono_Q a_fin.val j.val h1 hj_lt
          have hle2 := hmono_Q j.val c_fin.val h2 hc_lt
          exact (hb_iff_dist j).mpr ⟨by omega, by omega⟩
      have hflips := card_bool_flips_interval hn b ha_ge1 hac hc_le hinterval
      rw [← hflips]
      refine Finset.card_bij (fun (s : Fin n) _ ↦
        ⟨(s.val + n - s_out.val) % n, Nat.mod_lt _ (by omega : 0 < n)⟩) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hsh1 : cycShift n s_out ((s.val + n - s_out.val) % n) = s := cycShift_cycDist s_out s
        have hsh2 : cycShift n s_out ((s.val + n - s_out.val) % n + 1) = cycNext n s := by
          rw [cycShift_succ, hsh1]
        simp only [b, Fin.val_castSucc, Fin.val_succ, hsh1, hsh2]
        by_cases hp1 : InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s) <;>
          by_cases hp2 : InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2
            (Q.verts (cycNext n s)) <;>
          (simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hp1 hp2 hs ⊢
           simp [hp1, hp2] at hs ⊢)
      · intro s₁ _ s₂ _ heq
        have hval : (s₁.val + n - s_out.val) % n = (s₂.val + n - s_out.val) % n :=
          congrArg Fin.val heq
        have h1 := cycShift_cycDist s_out s₁
        have h2 := cycShift_cycDist s_out s₂
        change cycShift n s_out ((s₁.val + n - s_out.val) % n) = s₁ at h1
        change cycShift n s_out ((s₂.val + n - s_out.val) % n) = s₂ at h2
        rw [← h1, ← h2, hval]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_lt : j.val < n := j.isLt
        let s := cycShift n s_out j.val
        have hd : (s.val + n - s_out.val) % n = j.val := by
          have := cycDist_cycShift s_out j.val
          rw [cycDist_def, Nat.mod_eq_of_lt hj_lt] at this
          exact this
        refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hd⟩
        dsimp only [b, Fin.castSucc, Fin.succ] at hj
        have hsh2 : cycShift n s_out (j.val + 1) = cycNext n s := cycShift_succ s_out j.val
        change decide (InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s)) ≠
          decide (InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2
            (Q.verts (cycShift n s_out (j.val + 1)))) at hj
        rw [hsh2] at hj
        by_cases hp1 : InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s) <;>
          by_cases hp2 : InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2
            (Q.verts (cycNext n s)) <;>
          (simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hp1 hp2 hj ⊢
           simp [hp1, hp2] at hj ⊢)
    · rw [ite_eq_right h2]
      have h1_eq : P.interiorEdgeCount = 1 := by
        have hpos_i := (orientedCycle_interiorEdgeCount_eq hdisj (Or.inl hP) (Or.inl hQ)).2.1
        omega
      have hall_ext : ∀ j : ℕ, j < m - 1 →
          ¬ IsInteriorEdge (m + n) (P.dirEdge (cycShift m (cycNext m r) j)).1
            (P.dirEdge (cycShift m (cycNext m r) j)).2 := by
        intro j hj hint_j
        have hne_r : cycShift m (cycNext m r) j ≠ r := by
          intro heq
          have hd := cycDist_cycShift (cycNext m r) j
          rw [heq, Nat.mod_eq_of_lt (by omega)] at hd
          have hsum := cycDist_add_symm (show cycNext m r ≠ r by
            intro h; have := cycDist_cycNext (by omega : 2 ≤ m) r
            rw [h, cycDist_self] at this; omega)
          have hd1 := cycDist_cycNext (by omega : 2 ≤ m) r
          omega
        have hcard2 : 2 ≤ P.interiorEdgeCount := by
          have hsub : ({r, cycShift m (cycNext m r) j} : Finset (Fin m)) ⊆
              Finset.univ.filter fun q : Fin m ↦
                IsInteriorEdge (m + n) (P.dirEdge q).1 (P.dirEdge q).2 := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hq with rfl | rfl
            · exact hint
            · exact hint_j
          have hpair := Finset.card_pair hne_r.symm
          have hle := Finset.card_le_card hsub
          rw [P.interiorEdgeCount_eq_card_filter]
          omega
        omega
      have hP_exact : ∀ j : ℕ, j ≤ m - 1 →
          cycDist (m + n) (P.dirEdge r).2 (P.verts (cycShift m (cycNext m r) j)) = j := by
        intro j hj
        induction j with
        | zero => simp [OrientedCycle.dirEdge_snd]
        | succ j ih =>
          have hstep := hP_step j (by omega)
          have hnot_int := hall_ext j (by omega)
          have hne_step : (P.dirEdge (cycShift m (cycNext m r) j)).1 ≠
              (P.dirEdge (cycShift m (cycNext m r) j)).2 := P.dirEdge_ne _
          have hext_step : IsExteriorEdge (m + n) (P.dirEdge (cycShift m (cycNext m r) j)).1
              (P.dirEdge (cycShift m (cycNext m r) j)).2 := by
            rw [isInteriorEdge_iff] at hnot_int; grind
          rcases hext_step with ⟨_, h1 | h2⟩
          · simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at h1
            rw [← cycShift_succ] at h1
            have := ih (by omega)
            omega
          · exfalso
            have hih := ih (by omega)
            have hsum := cycDist_add_symm hne_step
            simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at h2 hsum hstep hih
            rw [← cycShift_succ] at h2 hsum
            have hlt_N := cycDist_lt (P.verts (cycNext m r))
              (P.verts (cycShift m (cycNext m r) (j + 1)))
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · have hstep1 := hP_step (0 + 1) (by omega)
              simp only [OrientedCycle.dirEdge_snd] at hstep1
              have hpos1 : 0 < cycDist (m + n) (P.verts (cycShift m (cycNext m r) (0 + 1)))
                  (P.verts (cycShift m (cycNext m r) (0 + 1 + 1))) := by
                rw [cycShift_succ (cycNext m r) (0 + 1)]
                exact cycDist_pos_iff.mpr (P.dirEdge_ne _)
              have hlt_N2 := cycDist_lt (P.verts (cycNext m r))
                (P.verts (cycShift m (cycNext m r) (0 + 1 + 1)))
              omega
            · omega
      have hvu_eq : cycDist (m + n) (P.dirEdge r).2 (P.dirEdge r).1 = m - 1 := by
        have := hP_exact (m - 1) (le_refl _)
        rw [h_end_shift] at this
        exact this
      have huv_eq : cycDist (m + n) (P.dirEdge r).1 (P.dirEdge r).2 = n + 1 := by
        have := cycDist_add_symm huv_ne
        omega
      have hall_Q_in : ∀ s : Fin n,
          InOpenArc (m + n) (P.dirEdge r).1 (P.dirEdge r).2 (Q.verts s) := by
        intro s
        have hne_u : Q.verts s ≠ (P.dirEdge r).1 :=
          fun h ↦ Set.disjoint_right.mp hdisj ⟨s, rfl⟩ ⟨r, h.symm⟩
        have hpos : 0 < cycDist (m + n) (P.dirEdge r).1 (Q.verts s) :=
          cycDist_pos_iff.mpr hne_u.symm
        have hle_n : cycDist (m + n) (P.dirEdge r).1 (Q.verts s) ≤ n := by
          by_contra hgt
          have hsum := cycDist_add_symm hne_u
          have hd_vq : cycDist (m + n) (P.dirEdge r).2 (Q.verts s) < m - 1 := by
            have hsub := cycDist_sub_of_le (u := (P.dirEdge r).1)
              (w := (P.dirEdge r).2) (x := Q.verts s) (by omega)
            have hsum2 := cycDist_add_symm (fun h ↦
              Set.disjoint_right.mp hdisj ⟨s, rfl⟩ ⟨cycNext m r, h.symm⟩)
            have hlt_ws := cycDist_lt (P.dirEdge r).1 (Q.verts s)
            simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd]
              at hsum hsum2 hsub hgt huv_eq hlt_ws ⊢
            omega
          let d := cycDist (m + n) (P.dirEdge r).2 (Q.verts s)
          have hd_lt : d < m - 1 := hd_vq
          have hq_eq : Q.verts s = P.verts (cycShift m (cycNext m r) d) := by
            have h1 := cycShift_cycDist (P.dirEdge r).2 (Q.verts s)
            have h2 := cycShift_cycDist (P.dirEdge r).2 (P.verts (cycShift m (cycNext m r) d))
            rw [hP_exact d (by omega)] at h2
            rw [← h1, ← h2]
          exact Set.disjoint_right.mp hdisj ⟨s, rfl⟩ ⟨cycShift m (cycNext m r) d, hq_eq.symm⟩
        rw [inOpenArc_iff]
        omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _
      simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hall_Q_in ⊢
      simp [hall_Q_in s, hall_Q_in (cycNext n s)]
  · rw [ite_eq_right hint]
    have hext : IsExteriorEdge (m + n) (P.dirEdge r).1 (P.dirEdge r).2 := by
      have hne := P.dirEdge_ne r
      rw [isInteriorEdge_iff] at hint; grind
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _
    simp only [not_or]
    exact ⟨not_crossesPosDir_of_isExteriorEdge_left hext,
      not_crossesPosDir_of_isExteriorEdge_left hext⟩

private lemma crossingCount_eq_sum_rowCrossingCard {N m n : ℕ}
    (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    crossingCount P Q = ∑ r : Fin m, rowCrossingCard P Q r := by
  classical
  dsimp only [crossingCount, rowCrossingCard]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.card_filter]

private lemma range_reverse {N k : ℕ} (C : OrientedCycle N k) :
    Set.range C.reverse.verts = Set.range C.verts := by
  ext x
  simp only [Set.mem_range, OrientedCycle.reverse_verts]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.rev, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r.rev, by simpa using hr⟩⟩

private lemma crossingCount_eq_of_isStrictlyIncreasing {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsStrictlyIncreasing) (hQ : Q.IsStrictlyIncreasing) :
    crossingCount P Q = if 2 ≤ P.interiorEdgeCount then 2 * P.interiorEdgeCount else 0 := by
  classical
  rw [crossingCount_eq_sum_rowCrossingCard]
  simp_rw [strictlyIncreasing_rowCrossingCard hdisj hP hQ]
  by_cases hi : 2 ≤ P.interiorEdgeCount
  · simp_rw [ite_eq_left hi]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
    rfl
  · simp [hi]

/-- **Lemma 4 (, second part, `2 ≤ i`)**: For two vertex-disjoint
monotonic cycles `P` and `Q` in $K_{m+n}$ with common interior edge count `i ≥ 2`, the number of
crossings between `P` and `Q` equals `2 * i`. -/
theorem crossingCount_eq_two_mul_of_two_le {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : 2 ≤ P.interiorEdgeCount) :
    crossingCount P Q = 2 * P.interiorEdgeCount := by
  have hdisj_PQ' : DisjointCycles P Q.reverse := by
    simpa [disjointCycles_iff, range_reverse] using hdisj
  have hdisj_P'Q : DisjointCycles P.reverse Q := by
    simpa [disjointCycles_iff, range_reverse] using hdisj
  have hdisj_P'Q' : DisjointCycles P.reverse Q.reverse := by
    simpa [disjointCycles_iff, range_reverse] using hdisj
  rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
  · rw [crossingCount_eq_of_isStrictlyIncreasing hdisj hP1 hQ1, ite_eq_left hi]
  · rw [← crossingCount_reverse_right,
      crossingCount_eq_of_isStrictlyIncreasing hdisj_PQ' hP1
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hQ2), ite_eq_left hi]
  · rw [← crossingCount_reverse_left,
      crossingCount_eq_of_isStrictlyIncreasing hdisj_P'Q
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hP2) hQ1,
      P.interiorEdgeCount_reverse, ite_eq_left hi]
  · rw [← crossingCount_reverse_left, ← crossingCount_reverse_right,
      crossingCount_eq_of_isStrictlyIncreasing hdisj_P'Q'
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hP2)
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hQ2),
      P.interiorEdgeCount_reverse, ite_eq_left hi]

/-- **Lemma 4 (, `i = 1` boundary case)**: When two vertex-disjoint
monotonic cycles `P` and `Q` in $K_{m+n}$ have `1` interior edge each, there are `0` crossings
between them (so `crossingCount P Q = 0 ≠ 2 * 1`). -/
theorem crossingCount_eq_zero_of_one {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : P.interiorEdgeCount = 1) :
    crossingCount P Q = 0 := by
  have hnot2 : ¬ 2 ≤ P.interiorEdgeCount := by omega
  have hdisj_PQ' : DisjointCycles P Q.reverse := by
    simpa [disjointCycles_iff, range_reverse] using hdisj
  have hdisj_P'Q : DisjointCycles P.reverse Q := by
    simpa [disjointCycles_iff, range_reverse] using hdisj
  have hdisj_P'Q' : DisjointCycles P.reverse Q.reverse := by
    simpa [disjointCycles_iff, range_reverse] using hdisj
  rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
  · rw [crossingCount_eq_of_isStrictlyIncreasing hdisj hP1 hQ1, ite_eq_right hnot2]
  · rw [← crossingCount_reverse_right,
      crossingCount_eq_of_isStrictlyIncreasing hdisj_PQ' hP1
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hQ2), ite_eq_right hnot2]
  · rw [← crossingCount_reverse_left,
      crossingCount_eq_of_isStrictlyIncreasing hdisj_P'Q
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hP2) hQ1,
      P.interiorEdgeCount_reverse, ite_eq_right hnot2]
  · rw [← crossingCount_reverse_left, ← crossingCount_reverse_right,
      crossingCount_eq_of_isStrictlyIncreasing hdisj_P'Q'
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hP2)
        (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hQ2),
      P.interiorEdgeCount_reverse, ite_eq_right hnot2]

end CrossingCount

end Papers.arxiv_2301_02082
