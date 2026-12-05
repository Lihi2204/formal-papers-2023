module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.DifferenceGraph
public import Mathlib.Data.Set.Card

/-!
# Section IV.B — Maximal Shared Subpaths Bijection, Lemma 3, and Figure 2(a)

This module completes the formalization of Section IV.A–B (`main.tex` lines 595–629) of Kel
Levick and Ilan Shomorony, *Fundamental Limits of Multiple Sequence Reconstruction from
Substrings* (`arXiv:2305.05820v1`):

1. **Extension, equivalence, and cardinality of maximal shared subpaths**:
   - `exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts` and `maximalSharedSubpathsEquiv`:
     under $2 \le k < n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$,
     every start node in `sharedSubpathStarts k X X'` extends uniquely to a maximal shared
     subpath in $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$, yielding a canonical
     bijection between maximal shared subpaths and `sharedSubpathStarts k X X'`.
   - `finite_isMaximalSharedSubpath` and
     `ncard_isMaximalSharedSubpath_eq_card_sharedSubpathStarts`.
2. **Window traversal lower bound on incorrect sequences**:
   - `not_mem_sharedSubpathStarts_of_prev_kmerAt_eq`, `sum_seqNodeMult_eq_card_filter`, and
     `two_le_sum_seqNodeMult_sharedSubpathStarts` (`main.tex` lines 613–622): every sequence
     $\mathbf{y} \in \tilde{\mathcal{X}} - \mathcal{X}$ traverses at least two maximal shared
     subpaths.
3. **Lemma 3 (`\label{lm:cpaths}`, `main.tex` lines 600–625)**:
   - `lemma_cpaths`:
     $|\mathcal{X} - \tilde{\mathcal{X}}| \le |\{p \mid \mathrm{IsMaximalSharedSubpath}\ k\ X\
     X'\ p\}|$.
   - `lemma_cpaths_starts`: finset-start-node form
     `diffDistance X X' ≤ (sharedSubpathStarts k X X').card`.
4. **Concrete Figure 2(a) witness** (`fig2a_nonvacuity`, `main.tex` Figure 2(a), lines 627–629,
   673–678): an explicit $c = 2$ ensemble $\mathcal{X}$ and alternative $\tilde{\mathcal{X}}$
   satisfying $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C} \cup \mathcal{D}$,
   $\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$, $|\mathcal{X} -
   \tilde{\mathcal{X}}| = 2$, `{p | IsMaximalSharedSubpath 5 fig2aX fig2aX' p} = {[u₁], [u₂]}`, and
   `.ncard = 2`.

## Main declarations

- `Papers.arxiv_2305_05820.exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts`,
  `Papers.arxiv_2305_05820.maximalSharedSubpathsEquiv`
- `Papers.arxiv_2305_05820.finite_isMaximalSharedSubpath`,
  `Papers.arxiv_2305_05820.ncard_isMaximalSharedSubpath_eq_card_sharedSubpathStarts`
- `Papers.arxiv_2305_05820.not_mem_sharedSubpathStarts_of_prev_kmerAt_eq`,
  `Papers.arxiv_2305_05820.two_le_sum_seqNodeMult_sharedSubpathStarts`
- `Papers.arxiv_2305_05820.lemma_cpaths`,
  `Papers.arxiv_2305_05820.lemma_cpaths_starts`
- `Papers.arxiv_2305_05820.fig2aSeq0`, `Papers.arxiv_2305_05820.fig2aSeq1`,
  `Papers.arxiv_2305_05820.fig2aAlt0`, `Papers.arxiv_2305_05820.fig2aAlt1`,
  `Papers.arxiv_2305_05820.fig2aX`, `Papers.arxiv_2305_05820.fig2aX'`,
  `Papers.arxiv_2305_05820.fig2a_nonvacuity`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`), Section IV.A–B
(lines 595–629, Lemma 3 `\label{lm:cpaths}`, Figure 2(a)).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_05820

/-! ### 1. Extension and bijection for maximal shared subpaths -/

private lemma two_le_card_of_two_mem {α : Type*} {s : Finset α}
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : 2 ≤ s.card := by
  classical
  have hsub : ({x, y} : Finset α) ⊆ s := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

private lemma extendSharedSubpath {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {i₁ i₂ : Fin m} (hi12 : i₁ ≠ i₂) :
    ∀ d : ℕ, ∀ (a₁ a₂ : Fin (n + 1 - k)) (u : Seq k),
      (n - k) - a₁.val = d →
      kmerAt k (X i₁) a₁ = u → kmerAt k (X i₂) a₂ = u →
      u ∈ diffSharedNodes k X X' →
      ∃ p : List (Seq k), IsSharedSubpath k X X' p ∧
        (∀ hp : p ≠ [], p.head hp = u) ∧
        (∀ w ∈ diffSharedNodes k X X', ∀ hp : p ≠ [],
          ¬ (diffDeBruijnGraph k X X').Adj (p.getLast hp) w)
  | _, a₁, a₂, u, _, hu1, hu2, hu_mem => by
    classical
    by_cases hsucc : ∃ w ∈ diffSharedNodes k X X', (diffDeBruijnGraph k X X').Adj u w
    · rcases hsucc with ⟨w, hw_mem, hadj⟩
      obtain ⟨ha₁, ha₂, hw1, hw2⟩ :=
        step_rigidity_of_adj_diffSharedNodes hk2 hkn hA hB hC hw_mem hadj hi12 hu1 hu2
      have hlt : (n - k) - (a₁.val + 1) < (n - k) - a₁.val := by omega
      obtain ⟨q, hq_sub, hq_head, hq_last⟩ :=
        extendSharedSubpath hk2 hkn hA hB hC hi12 ((n - k) - (a₁.val + 1))
          ⟨a₁.val + 1, ha₁⟩ ⟨a₂.val + 1, ha₂⟩ w rfl hw1 hw2 hw_mem
      have hq_ne : q ≠ [] := hq_sub.ne_nil
      have hq_chain : (u :: q).IsChain (diffDeBruijnGraph k X X').Adj := by
        rw [← List.cons_head_tail hq_ne, List.isChain_cons_cons, hq_head hq_ne]
        refine ⟨hadj, ?_⟩
        rw [← hq_head hq_ne, List.cons_head_tail hq_ne]
        exact hq_sub.isChain
      refine ⟨u :: q,
        isSharedSubpath_iff.mpr ⟨List.cons_ne_nil u q, hq_chain, fun z hz ↦ ?_⟩,
        fun _ ↦ rfl, fun z hz _ ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hzq
        · exact hu_mem
        · exact hq_sub.mem_diffSharedNodes hzq
      · simpa [List.getLast_cons hq_ne] using hq_last z hz hq_ne
    · refine ⟨[u],
        isSharedSubpath_iff.mpr ⟨List.cons_ne_nil u [], List.isChain_singleton u, fun z hz ↦ ?_⟩,
        fun _ ↦ rfl, fun z hz _ h_adj ↦ hsucc ⟨z, hz, ?_⟩⟩
      · simp only [List.mem_singleton] at hz; subst hz; exact hu_mem
      · simpa using h_adj
termination_by d => d

/-- Every start node $v \in \mathrm{sharedSubpathStarts}\ k\ X\ X'$ is the head vertex of a
maximal shared subpath in $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$. -/
theorem exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    {v : Seq k} (hv : v ∈ sharedSubpathStarts k X X') :
    ∃ p : List (Seq k), IsMaximalSharedSubpath k X X' p ∧
      ∀ hp : p ≠ [], p.head hp = v := by
  rw [mem_sharedSubpathStarts] at hv
  obtain ⟨hv_shared, hv_no_pred⟩ := hv
  obtain ⟨i₁, i₂, a₁, a₂, _, _, hi12, hv1, hv2⟩ :=
    exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC hv_shared
  obtain ⟨p, hp_sub, hp_head, hp_last⟩ :=
    extendSharedSubpath hk2 hkn hA hB hC hi12 ((n - k) - a₁.val) a₁ a₂ v rfl hv1 hv2 hv_shared
  refine ⟨p, isMaximalSharedSubpath_iff.mpr ⟨hp_sub, fun u hu hp ↦ ?_, hp_last⟩, hp_head⟩
  rw [hp_head hp]
  exact hv_no_pred u hu

/-- Explicit bijection between maximal shared subpaths in
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$ and their start nodes
`sharedSubpathStarts k X X'` under $2 \le k < n$ and
$\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$. -/
noncomputable def maximalSharedSubpathsEquiv {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) :
    {p : List (Seq k) // IsMaximalSharedSubpath k X X' p} ≃
      {v : Seq k // v ∈ sharedSubpathStarts k X X'} :=
  { toFun := fun p ↦
      ⟨p.1.head p.2.ne_nil, head_mem_sharedSubpathStarts_of_isMaximalSharedSubpath p.2⟩
    invFun := fun v ↦
      ⟨Classical.choose (exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts
          hk2 hkn hA hB hC v.2),
        (Classical.choose_spec (exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts
          hk2 hkn hA hB hC v.2)).1⟩
    left_inv := fun ⟨p, hp⟩ ↦ by
      ext1
      have hspec := Classical.choose_spec (exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts
        hk2 hkn hA hB hC (head_mem_sharedSubpathStarts_of_isMaximalSharedSubpath hp))
      exact eq_of_isMaximalSharedSubpath_of_head_eq hk2 hkn hA hB hC hspec.1 hp
        (hspec.2 hspec.1.ne_nil)
    right_inv := fun ⟨v, hv⟩ ↦ by
      ext1
      have hspec := Classical.choose_spec (exists_isMaximalSharedSubpath_of_mem_sharedSubpathStarts
        hk2 hkn hA hB hC hv)
      exact hspec.2 hspec.1.ne_nil }

/-- The set of maximal shared subpaths in $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$
is finite under $2 \le k < n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup
\mathcal{C}$. -/
theorem finite_isMaximalSharedSubpath {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) :
    {p : List (Seq k) | IsMaximalSharedSubpath k X X' p}.Finite :=
  Set.finite_coe_iff.mp
    (@Finite.of_equiv _ _ (sharedSubpathStarts k X X').finite_toSet.to_subtype
      (maximalSharedSubpathsEquiv hk2 hkn hA hB hC).symm)

/-- Under $2 \le k < n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$,
the number of maximal shared subpaths equals `(sharedSubpathStarts k X X').card`. -/
theorem ncard_isMaximalSharedSubpath_eq_card_sharedSubpathStarts {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k) :
    ({p : List (Seq k) | IsMaximalSharedSubpath k X X' p}).ncard =
      (sharedSubpathStarts k X X').card :=
  (Set.ncard_congr' (maximalSharedSubpathsEquiv hk2 hkn hA hB hC)).trans
    (Set.ncard_coe_finset (sharedSubpathStarts k X X'))

/-! ### 2. Window-traversal lower bound on $\tilde{\mathcal{X}} - \mathcal{X}$ -/

/-- If two sequences $i \ne j$ in `diffIndexFinset X X'` share a $k$-mer at internal positions
$a, d \ge 1$ and also share the immediately preceding $k$-mer at $a - 1, d - 1$, then
$\mathbf{x}_i(a) \notin \mathrm{sharedSubpathStarts}\ k\ X\ X'$. -/
theorem not_mem_sharedSubpathStarts_of_prev_kmerAt_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {i j : Fin m}
    (hi : i ∈ diffIndexFinset X X') (hj : j ∈ diffIndexFinset X X') (hij : i ≠ j)
    (a d : Fin (n + 1 - k)) (ha : 1 ≤ a.val) (hd : 1 ≤ d.val)
    (hprev : kmerAt k (X i) ⟨a.val - 1, by omega⟩ = kmerAt k (X j) ⟨d.val - 1, by omega⟩) :
    kmerAt k (X i) a ∉ sharedSubpathStarts k X X' := by
  rw [mem_sharedSubpathStarts]; rintro ⟨_, hno_pred⟩
  let u := kmerAt k (X i) ⟨a.val - 1, by omega⟩
  have hu_shared : u ∈ diffSharedNodes k X X' :=
    mem_diffSharedNodes_of_two_kmerAt_eq hk2 hkn hA hB hC hi hj hij rfl hprev.symm
  have hadj : (diffDeBruijnGraph k X X').Adj u (kmerAt k (X i) a) := by
    let e := kp1merAt k (X i) ⟨a.val - 1, by omega⟩
    rw [diffDeBruijnGraph_adj]
    refine ⟨e, ?_, by simp [e, u], ?_⟩
    · rw [mem_diffSpectrum, multisetEdgeMult_diffSeqMultiset_eq_sum_diffIndexFinset hkn hC]
      have he_pos : 0 < seqEdgeMult k (X i) e := by
        rw [seqEdgeMult_def, Finset.card_pos]; exact ⟨⟨a.val - 1, by omega⟩, by simp [e]⟩
      exact lt_of_lt_of_le he_pos
        (Finset.single_le_sum (f := fun l ↦ seqEdgeMult k (X l) e)
          (fun l _ ↦ Nat.zero_le _) hi)
    · dsimp [e]; rw [tail_kp1merAt]; congr 2; dsimp; omega
  exact hno_pred u hu_shared hadj

/-- Sum of `seqNodeMult k y v` over `v ∈ S` as the cardinality of window indices in `S`. -/
theorem sum_seqNodeMult_eq_card_filter {n k : ℕ} (y : Seq n) (S : Finset (Seq k)) :
    ∑ v ∈ S, seqNodeMult k y v =
      (Finset.univ.filter fun b : Fin (n + 1 - k) ↦ kmerAt k y b ∈ S).card := by
  simp only [seqNodeMult_def, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : kmerAt k y b ∈ S <;> simp [hb]

private lemma nodeMultiplicity_start_eq_one_of_not_eventC {m n k : ℕ} (hkn : k ≤ n)
    {X : SeqEnsemble m n} (hC : X ∉ eventC m n k) (i : Fin m) :
    nodeMultiplicity k X (kmerAt k (X i) ⟨0, by omega⟩) = 1 := by
  rw [nodeMultiplicity_eq_card_filter]
  have hset : (Finset.univ.filter fun p : Fin m × Fin (n + 1 - k) ↦
      kmerAt k (X p.1) p.2 = kmerAt k (X i) ⟨0, by omega⟩) = {(i, ⟨0, by omega⟩)} := by
    ext ⟨j, a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    by_contra hnot
    have hcond : (⟨0, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j := by
      by_contra h; push Not at h; exact hnot ⟨h.2.symm, h.1.symm⟩
    exact hC (mem_eventC.mpr (Or.inl ⟨hkn, i, j, a, hcond, heq.symm⟩))
  rw [hset, Finset.card_singleton]

private lemma kp1merAt_mem_diffSpectrum_of_mem_diffSeqMultiset_right {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) {y : Seq n}
    (hy : y ∈ diffSeqMultiset X' X) (c : Fin (n - k)) :
    kp1merAt k y c ∈ diffSpectrum k X X' := by
  simp only [mem_diffSpectrum, multisetEdgeMult_diff_eq hk2 hkn hA hB hC hspec]
  have h1 : seqEdgeMult k y (kp1merAt k y c) ≤
      multisetEdgeMult k (diffSeqMultiset X' X) (kp1merAt k y c) := by
    rw [multisetEdgeMult_def]
    exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hy)
  have h2 : 0 < seqEdgeMult k y (kp1merAt k y c) := by
    rw [seqEdgeMult_def, Finset.card_pos]; exact ⟨c, by simp⟩
  omega

private lemma exists_mem_diffIndexFinset_of_mem_diffSpectrum {m n k : ℕ} (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hC : X ∉ eventC m n k) {e : Seq (k + 1)}
    (he : e ∈ diffSpectrum k X X') :
    ∃ j ∈ diffIndexFinset X X', ∃ d : Fin (n - k), kp1merAt k (X j) d = e := by
  simp only [mem_diffSpectrum,
    multisetEdgeMult_diffSeqMultiset_eq_sum_diffIndexFinset hkn hC] at he
  obtain ⟨j, hj, hj_pos⟩ := Finset.sum_pos_iff.mp he
  rw [seqEdgeMult_def, Finset.card_pos] at hj_pos; rcases hj_pos with ⟨d, hd⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd; exact ⟨j, hj, d, hd⟩

private lemma not_mem_ensembleMultiset_of_mem_diffSeqMultiset_right {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) {y : Seq n}
    (hy : y ∈ diffSeqMultiset X' X) : y ∉ ensembleMultiset X := by
  have hinj' : Function.Injective X' := by
    intro r₁ r₂ hr; by_contra hne
    rcases start_kmerAt_exists_of_spectrum_eq hkn hC hspec r₁ with ⟨i, hi⟩
    have hmult1 : nodeMultiplicity k X' (kmerAt k (X' r₁) ⟨0, by omega⟩) = 1 := by
      rw [lemma_fulldet hk2 hkn hA hB hC hspec, hi]
      exact nodeMultiplicity_start_eq_one_of_not_eventC (by omega) hC i
    rw [nodeMultiplicity_eq_card_filter] at hmult1
    have hge2 : 2 ≤ (Finset.univ.filter fun p : Fin m × Fin (n + 1 - k) ↦
        kmerAt k (X' p.1) p.2 = kmerAt k (X' r₁) ⟨0, by omega⟩).card :=
      two_le_card_of_two_mem (x := (r₁, ⟨0, by omega⟩)) (y := (r₂, ⟨0, by omega⟩))
        (by simp) (by simp [hr]) (fun h ↦ hne (congr_arg Prod.fst h))
    omega
  have hcount_le : Multiset.count y (ensembleMultiset X') ≤ 1 := by
    rw [ensembleMultiset_def]
    exact Multiset.nodup_iff_count_le_one.mp (Finset.univ.nodup.map hinj') y
  rw [← Multiset.count_pos, diffSeqMultiset_def, Multiset.count_sub] at hy
  rw [← Multiset.count_eq_zero]; omega

private lemma mem_sharedSubpathStarts_of_mem_of_prev_notMem {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) {y : Seq n}
    (hy : y ∈ diffSeqMultiset X' X) {b : Fin (n + 1 - k)} (hb : 1 ≤ b.val)
    (hmem : kmerAt k y b ∈ diffSharedNodes k X X')
    (hprev : kmerAt k y ⟨b.val - 1, by omega⟩ ∉ diffSharedNodes k X X') :
    kmerAt k y b ∈ sharedSubpathStarts k X X' := by
  rw [mem_sharedSubpathStarts]; refine ⟨hmem, fun u hu hadj ↦ hprev ?_⟩
  obtain ⟨j, _, c, hec⟩ := exists_mem_diffIndexFinset_of_mem_diffSpectrum (by omega) hC
    (kp1merAt_mem_diffSpectrum_of_mem_diffSeqMultiset_right hk2 hkn hA hB hC hspec hy
      ⟨b.val - 1, by omega⟩)
  have htail : kmerAt k (X j) ⟨c.val + 1, by omega⟩ = kmerAt k y b := by
    have ht := congr_arg Fin.tail hec
    simp only [tail_kp1merAt] at ht; refine ht.trans ?_; congr 2; omega
  have hinit : kmerAt k (X j) ⟨c.val, by omega⟩ = kmerAt k y ⟨b.val - 1, by omega⟩ := by
    simpa [init_kp1merAt] using congr_arg Fin.init hec
  rw [← hinit, prev_kmerAt_eq_of_adj_diffSharedNodes hk2 hkn hA hB hC hu hmem hadj (by omega) htail]
  exact hu

private lemma kmerAt_step_forward_of_not_mem_diffSharedNodes {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) {y : Seq n}
    (hy : y ∈ diffSeqMultiset X' X) {i₀ : Fin m} (hi₀ : i₀ ∈ diffIndexFinset X X')
    {b : ℕ} (hb : b < n - k) (hnot : kmerAt k y ⟨b, by omega⟩ ∉ diffSharedNodes k X X')
    (hcur : kmerAt k y ⟨b, by omega⟩ = kmerAt k (X i₀) ⟨b, by omega⟩) :
    kmerAt k y ⟨b + 1, by omega⟩ = kmerAt k (X i₀) ⟨b + 1, by omega⟩ := by
  obtain ⟨j, hj, c, hc⟩ := exists_mem_diffIndexFinset_of_mem_diffSpectrum (by omega) hC
    (kp1merAt_mem_diffSpectrum_of_mem_diffSeqMultiset_right hk2 hkn hA hB hC hspec hy ⟨b, hb⟩)
  have hinit : kmerAt k (X j) ⟨c.val, by omega⟩ = kmerAt k y ⟨b, by omega⟩ := by
    simpa [init_kp1merAt] using congr_arg Fin.init hc
  have hji : j = i₀ := by
    by_contra hne
    exact hnot (mem_diffSharedNodes_of_two_kmerAt_eq hk2 (by omega) hA hB hC hj hi₀ hne hinit
      hcur.symm)
  subst hji
  have hcb : c.val = b := by
    by_contra hne
    exact hA (mem_eventA.mpr ⟨j, ⟨c.val, by omega⟩, ⟨b, by omega⟩,
      fun h ↦ hne (congr_arg Fin.val h), hinit.trans hcur⟩)
  have htail := congr_arg Fin.tail hc
  simp only [tail_kp1merAt] at htail; refine htail.symm.trans ?_; congr 2; omega

private lemma kmerAt_step_backward_of_not_start {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) {y : Seq n}
    (hy : y ∈ diffSeqMultiset X' X) {i₁ : Fin m} (hi₁ : i₁ ∈ diffIndexFinset X X')
    {c : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ n - k)
    (hnot_start : kmerAt k y ⟨c, by omega⟩ ∈ diffSharedNodes k X X' →
      kmerAt k y ⟨c - 1, by omega⟩ ∈ diffSharedNodes k X X')
    (hcur : kmerAt k y ⟨c, by omega⟩ = kmerAt k (X i₁) ⟨c, by omega⟩) :
    kmerAt k y ⟨c - 1, by omega⟩ = kmerAt k (X i₁) ⟨c - 1, by omega⟩ := by
  let e := kp1merAt k y ⟨c - 1, by omega⟩
  have he_mem : e ∈ diffSpectrum k X X' :=
    kp1merAt_mem_diffSpectrum_of_mem_diffSeqMultiset_right hk2 hkn hA hB hC hspec hy
      ⟨c - 1, by omega⟩
  by_cases hshared : kmerAt k y ⟨c, by omega⟩ ∈ diffSharedNodes k X X'
  · have hadj : (diffDeBruijnGraph k X X').Adj
        (kmerAt k y ⟨c - 1, by omega⟩) (kmerAt k y ⟨c, by omega⟩) := by
      rw [diffDeBruijnGraph_adj]
      refine ⟨e, he_mem, by simp [e], ?_⟩
      dsimp [e]; rw [tail_kp1merAt]; congr 2; dsimp; omega
    have hcur' : kmerAt k (X i₁) ⟨(c - 1) + 1, by omega⟩ = kmerAt k y ⟨c, by omega⟩ := by
      refine (?_ : kmerAt k (X i₁) ⟨(c - 1) + 1, by omega⟩ =
        kmerAt k (X i₁) ⟨c, by omega⟩).trans hcur.symm
      congr 2; omega
    exact (prev_kmerAt_eq_of_adj_diffSharedNodes hk2 hkn hA hB hC (hnot_start hshared) hshared
      hadj (by omega) hcur').symm
  · obtain ⟨j, hj, d, hd⟩ := exists_mem_diffIndexFinset_of_mem_diffSpectrum (by omega) hC he_mem
    have htail : kmerAt k (X j) ⟨d.val + 1, by omega⟩ = kmerAt k y ⟨c, by omega⟩ := by
      have ht := congr_arg Fin.tail hd
      simp only [tail_kp1merAt, e] at ht; refine ht.trans ?_; congr 2; omega
    have hji : j = i₁ := by
      by_contra hne
      exact hshared (mem_diffSharedNodes_of_two_kmerAt_eq hk2 (by omega) hA hB hC hj hi₁ hne
        htail hcur.symm)
    subst hji
    have hdc : d.val = c - 1 := by
      by_contra hne
      have hne' : (⟨d.val + 1, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c, by omega⟩ := by
        intro h; have hv_eq := congr_arg Fin.val h; dsimp at hv_eq; omega
      exact hA (mem_eventA.mpr ⟨j, ⟨d.val + 1, by omega⟩, ⟨c, by omega⟩, hne', htail.trans hcur⟩)
    have hinit := congr_arg Fin.init hd
    simp only [init_kp1merAt, e] at hinit; refine hinit.symm.trans ?_; congr 1; ext; exact hdc

/-- Under $2 \le k < n$,
$\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C} \cup \mathcal{D}$, and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$, every sequence
$y \in \tilde{\mathcal{X}} - \mathcal{X}$ traverses `sharedSubpathStarts k X X'` at least twice
(`main.tex` lines 613–622). -/
theorem two_le_sum_seqNodeMult_sharedSubpathStarts {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hD : X ∉ eventD m n k)
    (hspec : spectrum k X' = spectrum k X) {y : Seq n} (hy : y ∈ diffSeqMultiset X' X) :
    2 ≤ ∑ v ∈ sharedSubpathStarts k X X', seqNodeMult k y v := by
  rw [sum_seqNodeMult_eq_card_filter]
  have hy_not_X : y ∉ ensembleMultiset X :=
    not_mem_ensembleMultiset_of_mem_diffSeqMultiset_right hk2 hkn hA hB hC hspec hy
  have hmult_pos : ∀ a : Fin (n + 1 - k),
      0 < multisetNodeMult k (diffSeqMultiset X X') (kmerAt k y a) := fun a ↦ by
    rw [multisetNodeMult_diff_eq hk2 hkn hA hB hC hspec]
    have h1 : seqNodeMult k y (kmerAt k y a) ≤
        multisetNodeMult k (diffSeqMultiset X' X) (kmerAt k y a) := by
      rw [multisetNodeMult_def]
      exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hy)
    have h2 : 0 < seqNodeMult k y (kmerAt k y a) := by
      rw [seqNodeMult_def, Finset.card_pos]; exact ⟨a, by simp⟩
    omega
  have hy_ens : y ∈ ensembleMultiset X' := by
    rw [diffSeqMultiset_def] at hy
    exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hy
  simp only [ensembleMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and] at hy_ens
  rcases hy_ens with ⟨r, rfl⟩
  rcases start_kmerAt_exists_of_spectrum_eq hkn hC hspec r with ⟨i₀, hi₀_eq⟩
  rcases end_kmerAt_exists_of_spectrum_eq hkn hC hspec r with ⟨i₁, hi₁_eq⟩
  have h0_not_shared : kmerAt k (X' r) ⟨0, by omega⟩ ∉ diffSharedNodes k X X' := by
    rw [mem_diffSharedNodes]
    have h0_mult1 : nodeMultiplicity k X (kmerAt k (X' r) ⟨0, by omega⟩) = 1 := by
      rw [hi₀_eq]; exact nodeMultiplicity_start_eq_one_of_not_eventC (by omega) hC i₀
    have hle := multisetNodeMult_diffSeqMultiset_le_nodeMultiplicity X X'
      (kmerAt k (X' r) ⟨0, by omega⟩)
    omega
  have hi₀_mem : i₀ ∈ diffIndexFinset X X' := by
    have h0_pos := hmult_pos ⟨0, by omega⟩
    rw [multisetNodeMult_diffSeqMultiset_eq_sum_diffIndexFinset (by omega) hC] at h0_pos
    obtain ⟨j, hj, hj_pos⟩ := Finset.sum_pos_iff.mp h0_pos
    rw [seqNodeMult_def, Finset.card_pos] at hj_pos; rcases hj_pos with ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hji : j = i₀ := by
      by_contra hne
      exact hC (mem_eventC.mpr
        (Or.inl ⟨by omega, i₀, j, a, Or.inr (Ne.symm hne), hi₀_eq.symm.trans ha.symm⟩))
    rwa [← hji]
  have hi₁_mem : i₁ ∈ diffIndexFinset X X' := by
    have hn_pos := hmult_pos ⟨n - k, by omega⟩
    rw [multisetNodeMult_diffSeqMultiset_eq_sum_diffIndexFinset (by omega) hC] at hn_pos
    obtain ⟨j, hj, hj_pos⟩ := Finset.sum_pos_iff.mp hn_pos
    rw [seqNodeMult_def, Finset.card_pos] at hj_pos; rcases hj_pos with ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hji : j = i₁ := by
      by_contra hne
      exact hC (mem_eventC.mpr
        (Or.inr ⟨by omega, i₁, j, a, Or.inr (Ne.symm hne), hi₁_eq.symm.trans ha.symm⟩))
    rwa [← hji]
  let S := Finset.univ.filter fun b : Fin (n + 1 - k) ↦
    kmerAt k (X' r) b ∈ diffSharedNodes k X X'
  let T := Finset.univ.filter fun b : Fin (n + 1 - k) ↦
    kmerAt k (X' r) b ∈ sharedSubpathStarts k X X'
  have hfwd_of_notMem : ∀ (t : ℕ) (ht : t ≤ n - k),
      (∀ (b : ℕ) (hb : b < t), (⟨b, by omega⟩ : Fin (n + 1 - k)) ∉ S) →
      ∀ (b : ℕ) (hb : b ≤ t),
        kmerAt k (X' r) ⟨b, by omega⟩ = kmerAt k (X i₀) ⟨b, by omega⟩ := by
    intro t ht hnot b; induction b with
    | zero => intro _; exact hi₀_eq
    | succ b ih =>
      intro hb
      have hb_not : kmerAt k (X' r) ⟨b, by omega⟩ ∉ diffSharedNodes k X X' := by
        simpa [S] using hnot b (by omega)
      exact kmerAt_step_forward_of_not_mem_diffSharedNodes hk2 hkn hA hB hC hspec hy hi₀_mem
        (by omega) hb_not (ih (by omega))
  change 2 ≤ T.card; by_contra hlt2
  by_cases hS : S.Nonempty
  · let s := S.min' hS
    have hs_lt : s.val < n + 1 - k := s.isLt
    have hs_mem : s ∈ S := Finset.min'_mem S hS
    have hs_pos : 1 ≤ s.val := by
      by_contra h0; have hs0 : s = ⟨0, by omega⟩ := by ext; dsimp; omega
      rw [hs0] at hs_mem; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
      exact h0_not_shared hs_mem
    have hfwd := hfwd_of_notMem s.val (by omega) fun b hb hmem ↦
      not_le_of_gt (by change b < s.val; exact hb : (⟨b, by omega⟩ : Fin (n + 1 - k)) < s)
        (Finset.min'_le S _ hmem)
    have hs_T : s ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hs_prev_not : kmerAt k (X' r) ⟨s.val - 1, by omega⟩ ∉ diffSharedNodes k X X' := by
        have hlt_s : (⟨s.val - 1, by omega⟩ : Fin (n + 1 - k)) < s := by
          change s.val - 1 < s.val; omega
        simpa [S] using fun h ↦ not_le_of_gt hlt_s (Finset.min'_le S _ h)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
      exact mem_sharedSubpathStarts_of_mem_of_prev_notMem hk2 hkn hA hB hC hspec hy hs_pos
        hs_mem hs_prev_not
    have hbwd : ∀ (d : ℕ), d ≤ n - k - s.val →
        kmerAt k (X' r) ⟨n - k - d, by omega⟩ = kmerAt k (X i₁) ⟨n - k - d, by omega⟩ := by
      intro d; induction d with
      | zero => intro _; simpa using hi₁_eq
      | succ d ih =>
        intro hd; set c := n - k - d
        have hc_gt : s.val < c := by dsimp [c]; omega
        have hc_le : c ≤ n - k := by dsimp [c]; omega
        have hc_pos : 1 ≤ c := by omega
        have hc_not_T : (⟨c, by omega⟩ : Fin (n + 1 - k)) ∉ T := by
          intro hcT
          have hne_s : (⟨c, by omega⟩ : Fin (n + 1 - k)) ≠ s := by
            intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
          have h2 : 2 ≤ T.card := two_le_card_of_two_mem hcT hs_T hne_s; omega
        have hnot_start : kmerAt k (X' r) ⟨c, by omega⟩ ∈ diffSharedNodes k X X' →
            kmerAt k (X' r) ⟨c - 1, by omega⟩ ∈ diffSharedNodes k X X' := by
          intro hc_sh; by_contra hc_prev
          exact hc_not_T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_sharedSubpathStarts_of_mem_of_prev_notMem hk2 hkn hA hB hC hspec hy hc_pos
              hc_sh hc_prev⟩)
        have hstep := kmerAt_step_backward_of_not_start hk2 hkn hA hB hC hspec hy hi₁_mem
          (c := c) hc_pos hc_le hnot_start (ih (by omega))
        have hidx : (⟨n - k - (d + 1), by omega⟩ : Fin (n + 1 - k)) = ⟨c - 1, by omega⟩ := by
          ext; dsimp [c]; omega
        rwa [hidx]
    have hs_i0 : kmerAt k (X' r) s = kmerAt k (X i₀) s := hfwd s.val le_rfl
    have hs_i1 : kmerAt k (X' r) s = kmerAt k (X i₁) s := by
      have h := hbwd (n - k - s.val) le_rfl
      have hidx : (⟨n - k - (n - k - s.val), by omega⟩ : Fin (n + 1 - k)) = s := by
        ext; dsimp; omega
      rwa [hidx] at h
    by_cases hi01 : i₀ = i₁
    · subst hi01; apply hy_not_X
      simp only [ensembleMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
      refine ⟨i₀, (eq_of_forall_kmerAt_eq (k := k) (by omega) (by omega) fun b ↦ ?_).symm⟩
      by_cases hb : b.val ≤ s.val
      · exact hfwd b.val hb
      · have h := hbwd (n - k - b.val) (by omega)
        have hidx : (⟨n - k - (n - k - b.val), by omega⟩ : Fin (n + 1 - k)) = b := by
          ext; dsimp; omega
        rwa [hidx] at h
    · exact hD (mem_eventD.mpr ⟨i₀, i₁, s, hi01, hs_i0.symm.trans hs_i1⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hfwd := hfwd_of_notMem (n - k) le_rfl fun b _ ↦ by rw [hS]; simp
    apply hy_not_X
    simp only [ensembleMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    refine ⟨i₀,
      (eq_of_forall_kmerAt_eq (k := k) (by omega) (by omega) fun b ↦ hfwd b.val (by omega)).symm⟩

/-! ### 3. Lemma 3: lower bound on maximal shared subpaths -/

/-- Finset-start-node lower bound on maximal shared subpaths (`\label{lm:cpaths}`, `main.tex`
lines 600–625): under $2 \le k < n$,
$\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C} \cup \mathcal{D}$, and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$,
`diffDistance X X' ≤ (sharedSubpathStarts k X X').card`. -/
theorem lemma_cpaths_starts {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hD : X ∉ eventD m n k)
    (hspec : spectrum k X' = spectrum k X) :
    diffDistance X X' ≤ (sharedSubpathStarts k X X').card := by
  have hsum_multiset : ∀ (M : Multiset (Seq n)) (S : Finset (Seq k)),
      (M.map fun y ↦ ∑ v ∈ S, seqNodeMult k y v).sum = ∑ v ∈ S, multisetNodeMult k M v := by
    intro M S; induction M using Multiset.induction_on with
    | empty => simp [multisetNodeMult_def]
    | cons y M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, multisetNodeMult_def,
        ← Finset.sum_add_distrib]
  have h1 : 2 * diffDistance X X' ≤
      ((diffSeqMultiset X' X).map fun y ↦
        ∑ v ∈ sharedSubpathStarts k X X', seqNodeMult k y v).sum := by
    rw [diffDistance_symm X X', diffDistance_def]
    have hle : ((diffSeqMultiset X' X).map fun _ ↦ 2).sum ≤
        ((diffSeqMultiset X' X).map fun y ↦
          ∑ v ∈ sharedSubpathStarts k X X', seqNodeMult k y v).sum :=
      Multiset.sum_map_le_sum_map _ _ fun y hy ↦
        two_le_sum_seqNodeMult_sharedSubpathStarts hk2 hkn hA hB hC hD hspec hy
    simpa [mul_comm] using hle
  have h2 : ((diffSeqMultiset X' X).map fun y ↦
      ∑ v ∈ sharedSubpathStarts k X X', seqNodeMult k y v).sum =
      2 * (sharedSubpathStarts k X X').card := by
    rw [hsum_multiset]
    have hcongr : ∑ v ∈ sharedSubpathStarts k X X', multisetNodeMult k (diffSeqMultiset X' X) v =
        ∑ _v ∈ sharedSubpathStarts k X X', 2 := Finset.sum_congr rfl fun v hv ↦ by
      rw [← multisetNodeMult_diff_eq hk2 hkn hA hB hC hspec v]
      exact mem_diffSharedNodes.mp (sharedSubpathStarts_subset_diffSharedNodes X X' hv)
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Lower bound on the number of maximal shared subpaths (`\label{lm:cpaths}`, `main.tex`
lines 600–625):
Suppose $2 \le k < n$,
$\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C} \cup \mathcal{D}$, and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$. Then there are at least
$c = |\mathcal{X} - \tilde{\mathcal{X}}|$ maximal shared subpaths in
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$:
`diffDistance X X' ≤ ({p : List (Seq k) | IsMaximalSharedSubpath k X X' p}).ncard`. -/
theorem lemma_cpaths {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hD : X ∉ eventD m n k)
    (hspec : spectrum k X' = spectrum k X) :
    diffDistance X X' ≤ ({p : List (Seq k) | IsMaximalSharedSubpath k X X' p}).ncard := by
  rw [ncard_isMaximalSharedSubpath_eq_card_sharedSubpathStarts hk2 hkn hA hB hC]
  exact lemma_cpaths_starts hk2 hkn hA hB hC hD hspec

/-! ### 4. Concrete non-vacuity witness for Figure 2(a) ($c = 2$) -/

/-- First true sequence $\mathbf{x}_0 \in \{0,1\}^{14}$ in the Figure 2(a) witness ($k = 5$). -/
def fig2aSeq0 (i : Fin 14) : Bool :=
  match i.val with | 3 | 7 | 8 | 10 | 11 => true | _ => false

/-- Second true sequence $\mathbf{x}_1 \in \{0,1\}^{14}$ in the Figure 2(a) witness ($k = 5$). -/
def fig2aSeq1 (i : Fin 14) : Bool :=
  match i.val with | 2 | 3 | 5 | 6 | 10 => false | _ => true

/-- First middle-swapped sequence $\tilde{\mathbf{x}}_0 \in \{0,1\}^{14}$ in Figure 2(a). -/
def fig2aAlt0 (i : Fin 14) : Bool :=
  match i.val with | 3 | 6 | 7 | 8 | 10 | 11 => true | _ => false

/-- Second middle-swapped sequence $\tilde{\mathbf{x}}_1 \in \{0,1\}^{14}$ in Figure 2(a). -/
def fig2aAlt1 (i : Fin 14) : Bool :=
  match i.val with | 2 | 3 | 5 | 6 | 7 | 10 => false | _ => true

/-- True $2$-sequence ensemble $\mathcal{X}$ for the concrete Figure 2(a) witness. -/
def fig2aX (i : Fin 2) : Seq 14 := if i.val = 0 then fig2aSeq0 else fig2aSeq1

/-- Alternative $2$-sequence ensemble $\tilde{\mathcal{X}}$ for the concrete Figure 2(a) witness. -/
def fig2aX' (i : Fin 2) : Seq 14 := if i.val = 0 then fig2aAlt0 else fig2aAlt1

private lemma not_mem_eventC_iff {m n k : ℕ} (hkn : k ≤ n) {X : SeqEnsemble m n} :
    X ∉ eventC m n k ↔
      (¬ ∃ (i j : Fin m) (a : Fin (n + 1 - k)),
          ((⟨0, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
          kmerAt k (X i) ⟨0, by omega⟩ = kmerAt k (X j) a) ∧
      (¬ ∃ (i j : Fin m) (a : Fin (n + 1 - k)),
          ((⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
          kmerAt k (X i) ⟨n - k, by omega⟩ = kmerAt k (X j) a) := by
  rw [mem_eventC]; simp [hkn]

private lemma diffDistance_eq_of_forall_ne {m n : ℕ} {X X' : SeqEnsemble m n}
    (hne : ∀ i j : Fin m, X i ≠ X' j) : diffDistance X X' = m := by
  have hdisj : Disjoint (ensembleMultiset X) (ensembleMultiset X') :=
    Multiset.disjoint_left.mpr fun hy₁ hy₂ ↦ by
      simp only [ensembleMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and] at hy₁ hy₂
      rcases hy₁ with ⟨i, rfl⟩; rcases hy₂ with ⟨j, hj⟩; exact hne i j hj.symm
  have hcommon : commonSeqMultiset X X' = 0 := by
    rw [commonSeqMultiset_def]
    exact Multiset.inter_eq_zero_iff_disjoint.mpr hdisj
  have hadd := commonSeqMultiset_add_diffSeqMultiset X X'
  rw [hcommon, zero_add] at hadd
  rw [diffDistance_def, hadd, ensembleMultiset_def]
  simp

/-- Concrete non-vacuity witness matching `\label{fig:examples}` (`main.tex` lines 627–629,
673–678) and `\label{lm:cpaths}` (`lemma_cpaths`) at $m = 2$, $n = 14$, $k = 5$, $c = 2$. -/
theorem fig2a_nonvacuity :
    fig2aX ∉ eventA 2 14 5 ∧ fig2aX ∉ eventB 2 14 5 ∧
    fig2aX ∉ eventC 2 14 5 ∧ fig2aX ∉ eventD 2 14 5 ∧
    spectrum 5 fig2aX' = spectrum 5 fig2aX ∧ diffDistance fig2aX fig2aX' = 2 ∧
    (sharedSubpathStarts 5 fig2aX fig2aX').card = 2 ∧
    {p : List (Seq 5) | IsMaximalSharedSubpath 5 fig2aX fig2aX' p} =
      {[kmerAt 5 (fig2aX 0) 1], [kmerAt 5 (fig2aX 0) 7]} ∧
    ({p : List (Seq 5) | IsMaximalSharedSubpath 5 fig2aX fig2aX' p}).ncard = 2 := by
  have h01 : ∀ a c : Fin 10, kmerAt 5 (fig2aX 0) a = kmerAt 5 (fig2aX 1) c →
      (a = 1 ∧ c = 2) ∨ (a = 7 ∧ c = 8) := by decide
  have hA : fig2aX ∉ eventA 2 14 5 := by
    rw [mem_eventA]; rintro ⟨i, a, b, hab, heq⟩
    fin_cases i <;> revert a b hab heq <;> decide
  have hB : fig2aX ∉ eventB 2 14 5 := by
    rw [mem_eventB]; rintro ⟨i, j, l, a, b, c, d, hij, hil, h1, h2, hab, hba, hcond⟩
    fin_cases i <;> fin_cases j <;> fin_cases l
    · exact hij rfl
    · exact hij rfl
    · exact hil rfl
    · rcases h01 a c h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h01 b d h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hab hba hcond <;> decide
    · rcases h01 c a h1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h01 d b h2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hab hba hcond <;> decide
    · exact hil rfl
    · exact hij rfl
    · exact hij rfl
  have hC : fig2aX ∉ eventC 2 14 5 := by rw [not_mem_eventC_iff (by decide : 5 ≤ 14)]; decide
  have hD : fig2aX ∉ eventD 2 14 5 := by rw [mem_eventD]; decide
  let f : Fin 2 × Fin 9 → Fin 2 × Fin 9 := fun p ↦
    if p.1.val = 0 then
      if h : 1 ≤ p.2.val ∧ p.2.val ≤ 6 then (⟨1, by omega⟩, ⟨p.2.val + 1, by omega⟩) else p
    else if h : 2 ≤ p.2.val ∧ p.2.val ≤ 7 then (⟨0, by omega⟩, ⟨p.2.val - 1, by omega⟩) else p
  have hf_invol : ∀ p : Fin 2 × Fin 9, f (f p) = p := by decide
  have hf_eq : ∀ p : Fin 2 × Fin 9,
      kp1merAt 5 (fig2aX' p.1) p.2 = kp1merAt 5 (fig2aX (f p).1) (f p).2 := by decide
  have hspec : spectrum 5 fig2aX' = spectrum 5 fig2aX := by
    ext e; simp only [mem_spectrum]; constructor
    · rintro ⟨i, j, rfl⟩; exact ⟨(f (i, j)).1, (f (i, j)).2, (hf_eq (i, j)).symm⟩
    · rintro ⟨i, j, rfl⟩
      refine ⟨(f (i, j)).1, (f (i, j)).2, ?_⟩
      have := hf_eq (f (i, j)); rwa [hf_invol (i, j)] at this
  have hdist : diffDistance fig2aX fig2aX' = 2 := diffDistance_eq_of_forall_ne (by decide)
  let u₁ : Seq 5 := kmerAt 5 (fig2aX 0) 1
  let u₂ : Seq 5 := kmerAt 5 (fig2aX 0) 7
  have hsub : diffSharedNodes 5 fig2aX fig2aX' ⊆ ({u₁, u₂} : Finset (Seq 5)) := fun v hv ↦ by
    obtain ⟨i₁, i₂, a₁, a₂, _, _, hi12, h1, h2⟩ :=
      exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by decide) hA hC hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases i₁ <;> fin_cases i₂
    · exact (hi12 rfl).elim
    · rcases h01 a₁ a₂ (h1.trans h2.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    · rcases h01 a₂ a₁ (h2.trans h1.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl h2.symm
      · exact Or.inr h2.symm
    · exact (hi12 rfl).elim
  have hle1 := lemma_cpaths_starts (by decide) (by decide) hA hB hC hD hspec
  have hle2 : (sharedSubpathStarts 5 fig2aX fig2aX').card ≤ 2 :=
    ((Finset.card_le_card (sharedSubpathStarts_subset_diffSharedNodes fig2aX fig2aX')).trans
      (Finset.card_le_card hsub)).trans Finset.card_le_two
  have hstarts_card : (sharedSubpathStarts 5 fig2aX fig2aX').card = 2 := by omega
  have hu12 : u₁ ≠ u₂ := by decide
  have hstarts_eq : sharedSubpathStarts 5 fig2aX fig2aX' = {u₁, u₂} :=
    Finset.eq_of_subset_of_card_le
      ((sharedSubpathStarts_subset_diffSharedNodes fig2aX fig2aX').trans hsub)
      (by rw [Finset.card_pair hu12]; exact hstarts_card.ge)
  have hu1_start : u₁ ∈ sharedSubpathStarts 5 fig2aX fig2aX' := by rw [hstarts_eq]; simp
  have hu2_start : u₂ ∈ sharedSubpathStarts 5 fig2aX fig2aX' := by rw [hstarts_eq]; simp
  have hno_pair : ∀ a ∈ ({u₁, u₂} : Finset (Seq 5)),
      ∀ b ∈ ({u₁, u₂} : Finset (Seq 5)), Fin.tail a ≠ Fin.init b := by decide
  have hno_out : ∀ a ∈ ({u₁, u₂} : Finset (Seq 5)),
      ∀ w ∈ diffSharedNodes 5 fig2aX fig2aX', ¬ (diffDeBruijnGraph 5 fig2aX fig2aX').Adj a w := by
    intro a ha w hw hadj
    rw [diffDeBruijnGraph_adj] at hadj; rcases hadj with ⟨e, _, rfl, rfl⟩
    exact hno_pair (Fin.init e) ha (Fin.tail e) (hsub hw) (by ext r; rfl)
  have hu1_max : IsMaximalSharedSubpath 5 fig2aX fig2aX' [u₁] :=
    isMaximalSharedSubpath_iff.mpr
      ⟨isSharedSubpath_iff.mpr ⟨List.cons_ne_nil _ _, List.isChain_singleton _, fun z hz ↦ by
        simp only [List.mem_singleton] at hz; subst hz
        exact sharedSubpathStarts_subset_diffSharedNodes _ _ hu1_start⟩,
      fun u hu _ ↦ (mem_sharedSubpathStarts.mp hu1_start).2 u hu,
      fun w hw _ ↦ hno_out u₁ (by simp) w hw⟩
  have hu2_max : IsMaximalSharedSubpath 5 fig2aX fig2aX' [u₂] :=
    isMaximalSharedSubpath_iff.mpr
      ⟨isSharedSubpath_iff.mpr ⟨List.cons_ne_nil _ _, List.isChain_singleton _, fun z hz ↦ by
        simp only [List.mem_singleton] at hz; subst hz
        exact sharedSubpathStarts_subset_diffSharedNodes _ _ hu2_start⟩,
      fun u hu _ ↦ (mem_sharedSubpathStarts.mp hu2_start).2 u hu,
      fun w hw _ ↦ hno_out u₂ (by simp) w hw⟩
  have hmax_set : {p : List (Seq 5) | IsMaximalSharedSubpath 5 fig2aX fig2aX' p} =
      {[u₁], [u₂]} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    have hhd := head_mem_sharedSubpathStarts_of_isMaximalSharedSubpath hp
    rw [hstarts_eq, Finset.mem_insert, Finset.mem_singleton] at hhd
    rcases hhd with h1 | h2
    · left; exact eq_of_isMaximalSharedSubpath_of_head_eq (by decide) (by decide) hA hB hC
        hp hu1_max h1
    · right; exact eq_of_isMaximalSharedSubpath_of_head_eq (by decide) (by decide) hA hB hC
        hp hu2_max h2
  have hmax_ncard :
      ({p : List (Seq 5) | IsMaximalSharedSubpath 5 fig2aX fig2aX' p}).ncard = 2 := by
    rw [ncard_isMaximalSharedSubpath_eq_card_sharedSubpathStarts (by decide) (by decide) hA hB hC,
      hstarts_card]
  exact ⟨hA, hB, hC, hD, hspec, hdist, hstarts_card, hmax_set, hmax_ncard⟩

end Papers.arxiv_2305_05820
