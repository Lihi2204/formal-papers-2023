module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh Jana, "Inverse Formulae for
   $q$-analogues of Bipartite Distance Matrix", arXiv:2309.10320,
   https://arxiv.org/abs/2309.10320. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10320.Defs
public import Papers.arxiv_2309_10320.TreePeeling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Properties of $q$-Tau Vectors and Row/Column Sums of the $q$-Bipartite Laplacian

This module establishes the recursive structure of the vectors `qTauRight` and `qTauLeft` under
attaching a $P_2$ and proves the row-sum and column-sum identities for `qBipartiteLaplacian`
over any commutative ring:

1. Sharp attachment recursions for `qTauRight` and `qTauLeft` under `attachP2` at `B.r k` or
   `B.l k` (`qTauRight_attachP2_r`, `qTauRight_attachP2_l`, `qTauLeft_attachP2_l`,
   `qTauLeft_attachP2_r`), including the `q ^ 2` correction on `Pi.single k 1` in the `B.r k`
   case, together with their `q = 1` specializations.
2. Explicit `pathGraph 4` counterexample (`lem_prop_taur_part_a_paper_counterexample`) showing
   that the unscaled `q = 1` coordinate vector `Pi.single k 1` in the literal printed statement
   fails whenever `q ^ 2 ≠ 1` (witnessed concretely at `q = (2 : ℤ)`).
3. Row-sum and column-sum identities for `qBipartiteLaplacian` (`qBipartiteLaplacian_mulVec_one`
   and `qBipartiteLaplacian_vecMul_one`, Theorem `th: properties`) and their `q = 1`
   specializations (`bipartiteLaplacian_mulVec_one` and `bipartiteLaplacian_vecMul_one`).
-/

public section

namespace Papers.arxiv_2309_10320

open SimpleGraph Matrix

/-! ### 1. Attachment Recursions for `qTauRight` and `qTauLeft` -/

section TauAttachment

/-- For `p = 1`, the single entry of `qTauRight` equals `1`. -/
theorem qTauRight_of_one {V R : Type*} [Fintype V] [CommRing R] {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T 1) (q : R) : qTauRight T B q 0 = 1 := by
  rw [qTauRight_apply, qTauVec_def, ncard_neighborSet_r_of_one B, diffVal_r_of_one hT B]
  norm_num

/-- For `p = 1`, the single entry of `qTauLeft` equals `1`. -/
theorem qTauLeft_of_one {V R : Type*} [Fintype V] [CommRing R] {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T 1) (q : R) : qTauLeft T B q 0 = 1 := by
  simpa using qTauRight_of_one hT B.swap q

/-- **Attachment recursion (`lem: prop of taur` (a), sharp repair)**: attaching a $P_2$ at
`B.r k` shifts `qTauRight` by `-(1 + diffVal T B.matching (B.r k))` times
`Fin.snoc (q ^ 2 • Pi.single k 1) (-1)`. -/
theorem qTauRight_attachP2_r {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qTauRight (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q =
      Fin.snoc (qTauRight T B q) 0 -
        (1 + (diffVal T B.matching (B.r k) : R)) • Fin.snoc (q ^ 2 • Pi.single k 1) (-1) := by
  classical
  let T_hat := attachP2 T (B.r k); let B_hat := attachP2Bipartition B (B.r k)
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [qTauRight_apply, attachP2Bipartition_r_last_of_mem_r B
      (B.r_mem_range_r k), qTauVec_def, ncard_attachP2_neighborSet_inr_one,
      diffVal_attachP2_inr_one hT B (B.r k), Pi.sub_apply, Pi.smul_apply, Fin.snoc_last,
      smul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_one]
    ring
  | cast j =>
    have hdiff : diffVal T_hat B_hat.matching (.inl (B.r j)) = diffVal T B.matching (B.r j) := by
      rw [diffVal_attachP2_inl hT B (B.r k) (B.r j)]
      have hno : ¬IsOddAltPath T B.matching (B.r k) (B.r j) :=
        fun h ↦ B.not_isAltPath_r_r k j h.isAltPath
      have hne : ¬IsEvenAltPath T B.matching (B.r k) (B.r j) :=
        fun h ↦ B.not_isAltPath_r_r k j h.isAltPath
      simp [hno, hne]
    simp only [T_hat, B_hat, qTauRight_apply, attachP2Bipartition_r_castSucc, qTauVec_def,
      Pi.sub_apply, Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul] at hdiff ⊢
    rw [hdiff]
    by_cases hjk : j = k
    · subst hjk
      rw [ncard_attachP2_neighborSet_inl_self, Nat.cast_add, Nat.cast_one, Pi.single_eq_same]
      ring
    · rw [ncard_attachP2_neighborSet_inl_of_ne T (B.r k) (fun h ↦ hjk (B.r_injective h)),
        Pi.single_eq_of_ne hjk]
      ring

/-- **Attachment recursion (`lem: prop of taur` (b))**: attaching a $P_2$ at `B.l k` appends
`1` to `qTauRight` and subtracts `Fin.snoc (qSignedDegVec T B q (B.l k)) 0`. -/
theorem qTauRight_attachP2_l {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qTauRight (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q =
      Fin.snoc (qTauRight T B q) 1 - Fin.snoc (qSignedDegVec T B q (B.l k)) 0 := by
  classical
  let T_hat := attachP2 T (B.l k); let B_hat := attachP2Bipartition B (B.l k)
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [qTauRight_apply, attachP2Bipartition_r_last_of_mem_l B
      (B.l_mem_range_l k), qTauVec_def, ncard_attachP2_neighborSet_inr_zero,
      diffVal_attachP2_inr_zero hT B (B.l k), Pi.sub_apply, Fin.snoc_last]
    norm_num
  | cast j =>
    have hdeg : (T_hat.neighborSet (.inl (B.r j))).ncard = (T.neighborSet (B.r j)).ncard :=
      ncard_attachP2_neighborSet_inl_of_ne T (B.l k) (B.r_ne_l j k)
    have hdiff := diffVal_attachP2_inl hT B (B.l k) (B.r j)
    simp only [T_hat, qTauRight_apply, attachP2Bipartition_r_castSucc, qTauVec_def,
      Pi.sub_apply, Fin.snoc_castSucc] at hdeg hdiff ⊢
    rw [hdeg, hdiff]
    by_cases ho : IsOddAltPath T B.matching (B.l k) (B.r j)
    · have he : ¬IsEvenAltPath T B.matching (B.l k) (B.r j) :=
        fun h ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT B.matching _ _ ⟨h, ho⟩
      rw [qSignedDegVec_apply_of_mem_l_odd T B q (B.l_mem_range_l k) ho, qDeg_def]
      simp only [ho, ↓reduceIte, Int.cast_add, Int.cast_one]
      ring
    · by_cases he : IsEvenAltPath T B.matching (B.l k) (B.r j)
      · rw [isAcyclic_qSignedDegVec_apply_of_mem_l_even hT.isAcyclic B q (B.l_mem_range_l k) he,
          qDeg_def]
        simp only [ho, ↓reduceIte, he, Int.cast_add, Int.cast_neg, Int.cast_one]
        ring
      · have hnalt : ¬IsAltPath T B.matching (B.l k) (B.r j) :=
          fun h ↦ (isEvenAltPath_or_isOddAltPath_of_isAltPath h).elim he ho
        rw [qSignedDegVec_apply_of_mem_l_not_alt T B q (B.l_mem_range_l k) hnalt]
        simp [ho, he]

/-- Dual attachment recursion for `qTauLeft` when attaching a $P_2$ at `B.l k`. -/
theorem qTauLeft_attachP2_l {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qTauLeft (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q =
      Fin.snoc (qTauLeft T B q) 0 -
        (1 + (diffVal T B.matching (B.l k) : R)) • Fin.snoc (q ^ 2 • Pi.single k 1) (-1) := by
  have h := qTauRight_attachP2_r hT B.swap q k
  rw [StandardBipartition.swap_r, ← attachP2Bipartition_swap, qTauRight_swap, qTauRight_swap,
    StandardBipartition.swap_matching] at h
  exact h

/-- Dual attachment recursion for `qTauLeft` when attaching a $P_2$ at `B.r k`. -/
theorem qTauLeft_attachP2_r {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p) :
    qTauLeft (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q =
      Fin.snoc (qTauLeft T B q) 1 - Fin.snoc (qSignedDegVec T B q (B.r k)) 0 := by
  have h := qTauRight_attachP2_l hT B.swap q k
  rw [StandardBipartition.swap_l, ← attachP2Bipartition_swap, qTauRight_swap, qTauRight_swap,
    qSignedDegVec_swap] at h
  exact h

/-- Specialization at `q = 1` of `qTauRight_attachP2_r`. -/
theorem tauRight_attachP2_r {V : Type*} [Fintype V] (R : Type*) [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    tauRight (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) R =
      Fin.snoc (tauRight T B R) 0 -
        (1 + (diffVal T B.matching (B.r k) : R)) • Fin.snoc (Pi.single k 1) (-1) := by
  have h := qTauRight_attachP2_r hT B (1 : R) k
  simpa using h

/-- Specialization at `q = 1` of `qTauRight_attachP2_l`. -/
theorem tauRight_attachP2_l {V : Type*} [Fintype V] (R : Type*) [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    tauRight (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) R =
      Fin.snoc (tauRight T B R) 1 - Fin.snoc (signedDegVec T B R (B.l k)) 0 := by
  have h := qTauRight_attachP2_l hT B (1 : R) k
  simpa [← qSignedDegVec_one] using h

/-- Specialization at `q = 1` of `qTauLeft_attachP2_l`. -/
theorem tauLeft_attachP2_l {V : Type*} [Fintype V] (R : Type*) [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    tauLeft (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) R =
      Fin.snoc (tauLeft T B R) 0 -
        (1 + (diffVal T B.matching (B.l k) : R)) • Fin.snoc (Pi.single k 1) (-1) := by
  have h := qTauLeft_attachP2_l hT B (1 : R) k
  simpa using h

/-- Specialization at `q = 1` of `qTauLeft_attachP2_r`. -/
theorem tauLeft_attachP2_r {V : Type*} [Fintype V] (R : Type*) [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (k : Fin p) :
    tauLeft (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) R =
      Fin.snoc (tauLeft T B R) 1 - Fin.snoc (signedDegVec T B R (B.r k)) 0 := by
  have h := qTauLeft_attachP2_r hT B (1 : R) k
  simpa [← qSignedDegVec_one] using h

end TauAttachment

/-! ### 2. Counterexample to the Unscaled `B.r k` Recursion on `pathGraph 4` -/

section Counterexample

/-- Standard bipartition of `pathGraph 4` (`0 - 1 - 2 - 3`) with left vertices `![0, 2]` and
right vertices `![1, 3]`. -/
def pathGraphFourBipartition : StandardBipartition (pathGraph 4) 2 where
  l := ![0, 2]
  r := ![1, 3]
  bij := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases x with i | i <;> rcases y with j | j <;>
        fin_cases i <;> fin_cases j <;> simp_all
    · intro v; fin_cases v
      · exact ⟨.inl 0, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inl 1, rfl⟩
      · exact ⟨.inr 1, rfl⟩
  isBipartiteWith := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro v ⟨i, rfl⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · intro u v huv
      rw [pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all
  adj_diag i := by fin_cases i <;> simp [pathGraph_adj]

@[simp] theorem pathGraphFourBipartition_l_zero : pathGraphFourBipartition.l 0 = 0 := by rfl
@[simp] theorem pathGraphFourBipartition_l_one : pathGraphFourBipartition.l 1 = 2 := by rfl
@[simp] theorem pathGraphFourBipartition_r_zero : pathGraphFourBipartition.r 0 = 1 := by rfl
@[simp] theorem pathGraphFourBipartition_r_one : pathGraphFourBipartition.r 1 = 3 := by rfl

private lemma pathGraphFour_isEvenAltPath_zero_three :
    IsEvenAltPath (pathGraph 4) pathGraphFourBipartition.matching 0 3 := by
  let h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  let h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  let h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  let w : (pathGraph 4).Walk 0 3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  rw [isEvenAltPath_def]
  refine ⟨w, ⟨?_, ?_⟩, Walk.not_nil_cons, by decide, fun i hi ↦ ?_, by decide⟩
  · refine Walk.IsTrail.mk ?_
    change [s(0, 1), s(1, 2), s(2, 3)].Nodup
    decide
  · change [0, 1, 2, 3].Nodup
    decide
  · rcases i with _ | _ | _ | i
    · have h0 : pathGraphFourBipartition.matching.Adj 0 1 :=
        (pathGraphFourBipartition.matching_adj_l_r 0 0).mpr rfl
      simpa [w] using h0
    · have h1 : ¬pathGraphFourBipartition.matching.Adj 1 2 :=
        (pathGraphFourBipartition.matching_adj_r_l 0 1).not.mpr (by decide)
      simpa [w] using h1
    · have h2 : pathGraphFourBipartition.matching.Adj 2 3 :=
        (pathGraphFourBipartition.matching_adj_l_r 1 1).mpr rfl
      simpa [w] using h2
    · simp only [w, Walk.length_cons, Walk.length_nil] at hi
      omega

private lemma diffVal_pathGraphFour_zero :
    diffVal (pathGraph 4) pathGraphFourBipartition.matching 0 = 0 := by
  classical
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  rw [isAcyclic_diffVal_eq_sum hT.isAcyclic]
  have h01_odd : IsOddAltPath (pathGraph 4) pathGraphFourBipartition.matching 0 1 :=
    isOddAltPath_of_matching_adj ((pathGraphFourBipartition.matching_adj_l_r 0 0).mpr rfl)
  have h01_neven : ¬IsEvenAltPath (pathGraph 4) pathGraphFourBipartition.matching 0 1 :=
    fun h ↦ isTree_not_isEvenAltPath_and_isOddAltPath hT _ _ _ ⟨h, h01_odd⟩
  have h02 : ¬IsEvenAltPath (pathGraph 4) pathGraphFourBipartition.matching 0 2 ∧
      ¬IsOddAltPath (pathGraph 4) pathGraphFourBipartition.matching 0 2 := by
    have hn := pathGraphFourBipartition.not_isAltPath_l_l 0 1
    exact ⟨fun h ↦ hn h.isAltPath, fun h ↦ hn h.isAltPath⟩
  have h03_even : IsEvenAltPath (pathGraph 4) pathGraphFourBipartition.matching 0 3 :=
    pathGraphFour_isEvenAltPath_zero_three
  rw [Fin.sum_univ_four]
  simp [h01_odd, h01_neven, h02.1, h02.2, h03_even]

private lemma ncard_pathGraphFour_neighborSet_zero :
    ((pathGraph 4).neighborSet 0).ncard = 1 := by
  have hs : (pathGraph 4).neighborSet 0 = {(1 : Fin 4)} := by
    ext w
    rw [mem_neighborSet, pathGraph_adj]
    fin_cases w <;> simp
  rw [hs, Set.ncard_singleton]

/-- **Case-1 counterexample to printed `lem: prop of taur` (a)**: on `pathGraph 4` with the
swapped standard bipartition `B₄ := pathGraphFourBipartition.swap` (`B₄.l = ![1, 3]`,
`B₄.r = ![0, 2]`), the pendant vertex `v = B₄.r 0 = 0` has `diffVal = 0`, and for every ring
element `q` with `q ^ 2 ≠ 1`, the `(Fin.castSucc 0)` entry of `qTauRight` on
`attachP2 (pathGraph 4) (B₄.r 0)` is `-q ^ 2`, which differs from the unscaled printed right-hand
side `qTauRight (pathGraph 4) B₄ q 0 - (1 + diffVal) * 1 = -1`. -/
theorem lem_prop_taur_part_a_paper_counterexample {R : Type*} [CommRing R] {q : R}
    (hq : q ^ 2 ≠ 1) :
    let B₄ := pathGraphFourBipartition.swap
    (pathGraph 4).IsTree ∧
      diffVal (pathGraph 4) B₄.matching (B₄.r 0) = 0 ∧
      qTauRight (attachP2 (pathGraph 4) (B₄.r 0)) (attachP2Bipartition B₄ (B₄.r 0)) q
        (Fin.castSucc 0) = -q ^ 2 ∧
      qTauRight (attachP2 (pathGraph 4) (B₄.r 0)) (attachP2Bipartition B₄ (B₄.r 0)) q
        (Fin.castSucc 0) ≠
        qTauRight (pathGraph 4) B₄ q 0 -
          (1 + (diffVal (pathGraph 4) B₄.matching (B₄.r 0) : R)) * 1 := by
  let B₄ := pathGraphFourBipartition.swap
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hr0 : B₄.r 0 = 0 := by simp [B₄, pathGraphFourBipartition]
  have hdiff : diffVal (pathGraph 4) B₄.matching (B₄.r 0) = 0 := by
    simpa [B₄, pathGraphFourBipartition] using diffVal_pathGraphFour_zero
  have htau0 : qTauRight (pathGraph 4) B₄ q 0 = 0 := by
    rw [qTauRight_apply, qTauVec_def, hr0, ncard_pathGraphFour_neighborSet_zero, ← hr0, hdiff]
    ring
  have hlhs : qTauRight (attachP2 (pathGraph 4) (B₄.r 0)) (attachP2Bipartition B₄ (B₄.r 0)) q
      (Fin.castSucc 0) = -q ^ 2 := by
    rw [qTauRight_attachP2_r hT B₄ q 0]
    simp only [Pi.sub_apply, Pi.smul_apply, Fin.snoc_castSucc, Pi.single_eq_same, smul_eq_mul,
      mul_one, htau0, hdiff]
    ring
  refine ⟨hT, hdiff, hlhs, ?_⟩
  rw [hlhs, htau0, hdiff]
  intro heq
  apply hq
  calc
    q ^ 2 = -(-q ^ 2) := by ring
    _ = -(0 - (1 + ((0 : ℤ) : R)) * 1) := by rw [heq]
    _ = 1 := by ring

/-- Concrete integer witness at `q = (2 : ℤ)` for `lem_prop_taur_part_a_paper_counterexample`. -/
theorem lem_prop_taur_part_a_paper_counterexample_int :
    let B₄ := pathGraphFourBipartition.swap
    qTauRight (attachP2 (pathGraph 4) (B₄.r 0)) (attachP2Bipartition B₄ (B₄.r 0)) (2 : ℤ)
      (Fin.castSucc 0) = -4 ∧
      qTauRight (pathGraph 4) B₄ (2 : ℤ) 0 -
        (1 + diffVal (pathGraph 4) B₄.matching (B₄.r 0)) * 1 = -1 ∧
      qTauRight (attachP2 (pathGraph 4) (B₄.r 0)) (attachP2Bipartition B₄ (B₄.r 0)) (2 : ℤ)
        (Fin.castSucc 0) ≠
        qTauRight (pathGraph 4) B₄ (2 : ℤ) 0 -
          (1 + diffVal (pathGraph 4) B₄.matching (B₄.r 0)) * 1 := by
  have h := lem_prop_taur_part_a_paper_counterexample (q := (2 : ℤ)) (by decide)
  rcases h with ⟨_, hdiff, hlhs, hne⟩
  have hr0 : pathGraphFourBipartition.swap.r 0 = 0 := by simp [pathGraphFourBipartition]
  refine ⟨by simpa using hlhs, ?_, hne⟩
  rw [qTauRight_apply, qTauVec_def, hr0, ncard_pathGraphFour_neighborSet_zero, ← hr0, hdiff]
  norm_num

/-- Direct refutation of the literal universally quantified formula printed in
`lem: prop of taur` (a). -/
theorem lem_prop_taur_part_a_paper_not_forall :
    ¬ (∀ {V R : Type} [Fintype V] [CommRing R] {p : ℕ} {T : SimpleGraph V},
      T.IsTree → ∀ (B : StandardBipartition T p) (q : R) (k : Fin p),
        qTauRight (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q =
          Fin.snoc (qTauRight T B q) 0 -
            (1 + (diffVal T B.matching (B.r k) : R)) •
              Fin.snoc (α := fun _ ↦ R) (Pi.single k 1) (-1)) := by
  intro hall
  let B₄ := pathGraphFourBipartition.swap
  have h := lem_prop_taur_part_a_paper_counterexample (q := (2 : ℤ)) (by decide)
  have hinst := congrFun (hall (isTree_pathGraph.mpr (by decide)) B₄ (2 : ℤ) 0) (Fin.castSucc 0)
  simp only [Pi.sub_apply, Pi.smul_apply, Fin.snoc_castSucc, Pi.single_eq_same, smul_eq_mul]
    at hinst
  exact h.2.2.2 hinst

end Counterexample

/-! ### 3. Row and Column Sums of `qBipartiteLaplacian` (`th: properties`) -/

section MatrixSums

private lemma sum_pi_single_one {R : Type*} [CommRing R] {p : ℕ} (k : Fin p) :
    ∑ j : Fin p, (Pi.single k (1 : R) : Fin p → R) j = 1 := by
  simp

/-- Inductive attachment step for `qBipartiteLaplacian_mulVec_one` at `v = B.l k`. -/
theorem qBipartiteLaplacian_mulVec_one_attachP2_l {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p)
    (ih : qBipartiteLaplacian T B q *ᵥ (fun _ ↦ 1) = (1 - q ^ 2) • qTauRight T B q) :
    qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q *ᵥ (fun _ ↦ 1) =
      (1 - q ^ 2) •
        qTauRight (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q := by
  let L_hat := qBipartiteLaplacian (attachP2 T (B.l k)) (attachP2Bipartition B (B.l k)) q
  let μ := qSignedDegVec T B q (B.l k)
  have hsub : L_hat.submatrix finSumFinEquiv finSumFinEquiv *ᵥ (fun _ ↦ (1 : R)) =
      (L_hat *ᵥ (fun _ ↦ 1)) ∘ finSumFinEquiv :=
    Matrix.submatrix_mulVec_equiv L_hat (fun _ ↦ (1 : R)) finSumFinEquiv finSumFinEquiv
  have hblock := congrArg (· *ᵥ (fun _ ↦ (1 : R))) (qBipartiteLaplacian_attachP2_l hT B q k)
  change L_hat.submatrix finSumFinEquiv finSumFinEquiv *ᵥ (fun _ ↦ (1 : R)) = _ at hblock
  rw [hsub, Matrix.fromBlocks_mulVec] at hblock
  change (L_hat *ᵥ (fun _ ↦ 1)) ∘ finSumFinEquiv =
    Sum.elim
      ((qBipartiteLaplacian T B q +
        q ^ 2 • Matrix.vecMulVec μ (Pi.single k (1 : R))) *ᵥ (fun _ ↦ 1) +
        Matrix.replicateCol (Fin 1) (-μ) *ᵥ (fun _ ↦ 1))
      (Matrix.replicateRow (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) *ᵥ
        (fun _ ↦ 1) + (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ (fun _ ↦ 1)) at hblock
  have htop : (qBipartiteLaplacian T B q +
      q ^ 2 • Matrix.vecMulVec μ (Pi.single k (1 : R))) *ᵥ (fun _ ↦ 1) +
      Matrix.replicateCol (Fin 1) (-μ) *ᵥ (fun _ ↦ 1) =
      (1 - q ^ 2) • (qTauRight T B q - μ) := by
    ext i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, mul_one,
      sum_pi_single_one k, Matrix.mulVec, Matrix.replicateCol_apply, Pi.neg_apply,
      Fin.sum_univ_one, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
    have hih := congrFun ih i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hih
    rw [hih]
    ring
  have hbot : Matrix.replicateRow (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) *ᵥ
      (fun _ ↦ 1) + (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ (fun _ ↦ 1) =
      fun _ ↦ (1 - q ^ 2 : R) := by
    ext i
    simp only [Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.mul_sum,
      sum_pi_single_one k]
    ring
  rw [htop, hbot] at hblock
  rw [qTauRight_attachP2_l hT B q k]
  ext i
  induction i using Fin.lastCases with
  | cast j =>
    have h : (L_hat *ᵥ (fun _ ↦ 1)) j.castSucc =
        (1 - q ^ 2) * (qTauRight T B q j - μ j) := by
      simpa [L_hat, μ, show finSumFinEquiv (.inl j) = j.castSucc from rfl] using
        congrFun hblock (.inl j)
    simpa [L_hat, μ] using h
  | last =>
    have h : (L_hat *ᵥ (fun _ ↦ 1)) (Fin.last p) = 1 - q ^ 2 := by
      simpa [L_hat, show finSumFinEquiv (.inr 0) = Fin.last p by ext; simp] using
        congrFun hblock (.inr 0)
    simpa [L_hat] using h

/-- Inductive attachment step for `qBipartiteLaplacian_mulVec_one` at `v = B.r k`. -/
theorem qBipartiteLaplacian_mulVec_one_attachP2_r {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) (k : Fin p)
    (ih : qBipartiteLaplacian T B q *ᵥ (fun _ ↦ 1) = (1 - q ^ 2) • qTauRight T B q) :
    qBipartiteLaplacian (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q *ᵥ (fun _ ↦ 1) =
      (1 - q ^ 2) •
        qTauRight (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q := by
  let L_hat := qBipartiteLaplacian (attachP2 T (B.r k)) (attachP2Bipartition B (B.r k)) q
  let μ := qSignedDegVec T B q (B.r k)
  let d : R := diffVal T B.matching (B.r k)
  have hsum : ∑ j : Fin p, μ j = (d + 1) * q ^ 2 - d := sum_qSignedDegVec hT B q (B.r k)
  have hsub : L_hat.submatrix finSumFinEquiv finSumFinEquiv *ᵥ (fun _ ↦ (1 : R)) =
      (L_hat *ᵥ (fun _ ↦ 1)) ∘ finSumFinEquiv :=
    Matrix.submatrix_mulVec_equiv L_hat (fun _ ↦ (1 : R)) finSumFinEquiv finSumFinEquiv
  have hblock := congrArg (· *ᵥ (fun _ ↦ (1 : R))) (qBipartiteLaplacian_attachP2_r hT B q k)
  change L_hat.submatrix finSumFinEquiv finSumFinEquiv *ᵥ (fun _ ↦ (1 : R)) = _ at hblock
  rw [hsub, Matrix.fromBlocks_mulVec] at hblock
  change (L_hat *ᵥ (fun _ ↦ 1)) ∘ finSumFinEquiv =
    Sum.elim
      ((qBipartiteLaplacian T B q +
        q ^ 2 • Matrix.vecMulVec (Pi.single k (1 : R)) μ) *ᵥ (fun _ ↦ 1) +
        Matrix.replicateCol (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) *ᵥ
          (fun _ ↦ 1))
      (Matrix.replicateRow (Fin 1) (-μ) *ᵥ (fun _ ↦ 1) +
        (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ (fun _ ↦ 1)) at hblock
  have htop : (qBipartiteLaplacian T B q +
      q ^ 2 • Matrix.vecMulVec (Pi.single k (1 : R)) μ) *ᵥ (fun _ ↦ 1) +
      Matrix.replicateCol (Fin 1) (-q ^ 2 • (Pi.single k (1 : R) : Fin p → R)) *ᵥ
        (fun _ ↦ 1) =
      (1 - q ^ 2) • (qTauRight T B q - (1 + d) • (q ^ 2 • Pi.single k (1 : R))) := by
    ext i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, mul_one,
      Matrix.mulVec, Matrix.replicateCol_apply, Fin.sum_univ_one,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    have hih := congrFun ih i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hih
    rw [hih, hsum]
    ring
  have hbot : Matrix.replicateRow (Fin 1) (-μ) *ᵥ (fun _ ↦ 1) +
      (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ (fun _ ↦ 1) =
      fun _ ↦ (1 - q ^ 2) * (1 + d) := by
    ext i
    simp only [Matrix.one_mulVec, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply,
      Pi.add_apply, Pi.neg_apply, Finset.sum_neg_distrib, mul_one]
    rw [hsum]
    ring
  rw [htop, hbot] at hblock
  rw [qTauRight_attachP2_r hT B q k]
  ext i
  induction i using Fin.lastCases with
  | cast j =>
    have h := congrFun hblock (.inl j)
    dsimp only [Function.comp_apply] at h
    rw [show finSumFinEquiv (.inl j) = j.castSucc from rfl] at h
    simpa [L_hat, d] using h
  | last =>
    have h := congrFun hblock (.inr 0)
    dsimp only [Function.comp_apply] at h
    rw [show finSumFinEquiv (.inr 0) = Fin.last p by ext; simp] at h
    simpa [L_hat, d] using h

/-- **Right multiplication by all-ones (`th: properties`, column sum identity)**:
`qBipartiteLaplacian T B q *ᵥ (fun _ ↦ 1) = (1 - q ^ 2) • qTauRight T B q`. -/
theorem qBipartiteLaplacian_mulVec_one {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    qBipartiteLaplacian T B q *ᵥ (fun _ ↦ 1) = (1 - q ^ 2) • qTauRight T B q := by
  induction p generalizing V with
  | zero => exact absurd (B.pos_of_isTree hT) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      ext i
      rw [Fin.eq_zero i, Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one,
        qBipartiteLaplacian_of_one B q, Pi.smul_apply, smul_eq_mul]
      have h0 : qTauRight T B q 0 = 1 := qTauRight_of_one hT B q
      rw [h0, mul_one]
    | succ n =>
      obtain ⟨S, B', v', e, σ, hT', hiso⟩ := exists_p2_peel hT B (by omega : 1 ≤ n + 1)
      have : Fintype S := Fintype.ofEquiv _ B'.equiv
      let T_hat := attachP2 (T.induce S) v'; let B_hat := attachP2Bipartition B' v'
      have hhat : qBipartiteLaplacian T_hat B_hat q *ᵥ (fun _ ↦ 1) =
          (1 - q ^ 2) • qTauRight T_hat B_hat q := by
        rcases B'.mem_or_mem v' with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact qBipartiteLaplacian_mulVec_one_attachP2_l hT' B' q k (ih hT' B')
        · exact qBipartiteLaplacian_mulVec_one_attachP2_r hT' B' q k (ih hT' B')
      have htrans : (qBipartiteLaplacian T B q *ᵥ (fun _ ↦ 1)) ∘ σ =
          ((1 - q ^ 2) • qTauRight T B q) ∘ σ := by
        have hL : (qBipartiteLaplacian T B q).submatrix σ σ =
            qBipartiteLaplacian T_hat B_hat q := by
          have h1 : (qBipartiteLaplacian T B q).reindex σ.symm σ.symm =
              qBipartiteLaplacian T_hat B_hat q := by
            rw [← qBipartiteLaplacian_reindex, hiso, qBipartiteLaplacian_isoMap]
          simpa [Matrix.reindex_apply] using h1
        have hR : qTauRight T B q ∘ σ = qTauRight T_hat B_hat q := by
          rw [← qTauRight_reindex, hiso, qTauRight_isoMap]
        have hsub :=
          Matrix.submatrix_mulVec_equiv (qBipartiteLaplacian T B q) (fun _ ↦ (1 : R)) σ σ
        change _ = (qBipartiteLaplacian T B q *ᵥ (fun _ ↦ 1)) ∘ σ at hsub
        rw [← hsub, hL, hhat, ← hR]
        rfl
      ext i
      simpa using congrFun htrans (σ.symm i)

/-- **Left multiplication by all-ones (`th: properties`, row sum identity)**:
`(fun _ ↦ 1) ᵥ* qBipartiteLaplacian T B q = (1 - q ^ 2) • qTauLeft T B q`. -/
theorem qBipartiteLaplacian_vecMul_one {V R : Type*} [Fintype V] [CommRing R] {p : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (B : StandardBipartition T p) (q : R) :
    (fun _ ↦ 1) ᵥ* qBipartiteLaplacian T B q = (1 - q ^ 2) • qTauLeft T B q := by
  rw [← Matrix.mulVec_transpose, ← qBipartiteLaplacian_swap,
    qBipartiteLaplacian_mulVec_one hT B.swap q, qTauRight_swap]

/-- Specialization at `q = 1`: all column sums of `bipartiteLaplacian T B R` vanish
(`bipartiteLaplacian T B R *ᵥ (fun _ ↦ 1) = 0`). -/
theorem bipartiteLaplacian_mulVec_one {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) :
    bipartiteLaplacian T B R *ᵥ (fun _ ↦ 1) = 0 := by
  have := Fintype.ofEquiv _ B.equiv
  rw [bipartiteLaplacian_def, qBipartiteLaplacian_mulVec_one hT B (1 : R)]
  simp

/-- Specialization at `q = 1`: all row sums of `bipartiteLaplacian T B R` vanish
(`(fun _ ↦ 1) ᵥ* bipartiteLaplacian T B R = 0`). -/
theorem bipartiteLaplacian_vecMul_one {V R : Type*} [CommRing R] {p : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (B : StandardBipartition T p) :
    (fun _ ↦ 1) ᵥ* bipartiteLaplacian T B R = 0 := by
  have := Fintype.ofEquiv _ B.equiv
  rw [bipartiteLaplacian_def, qBipartiteLaplacian_vecMul_one hT B (1 : R)]
  simp

end MatrixSums

end Papers.arxiv_2309_10320
