module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14113.CandidateSort

import Papers.arxiv_2310_14113.Appendix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Correctness and Complexity Analysis of `CandidateSort`

Formalization of Section 3.1 (`sec:discrete_alg`, `main.tex:319-397`) of Vitercik, Zampetakis,
and Zhang, *Sorting from Crowdsourced Comparisons using Expert Verifications* (`arXiv:2310.14113`).

## Main results

* `Papers.arxiv_2310_14113.candidateSort_correct`: **Theorem 3.1** (`algo-correct`,
  `main.tex:322-335`), proving that both the literal and repaired guarded `CandidateSort`
  algorithms return the exact ground-truth ordering on every $\vec{\nu}$-ambiguous graph and
  every graph obtained by switching two-cycles to simple edges.
* `Papers.arxiv_2310_14113.candidateSortSteps_heap_card_le`: proves the candidate-heap size
  invariant $|C_A|, |C_D| \le \nu_+ + \nu_-$ (`main.tex:320`) at every step.
* `Papers.arxiv_2310_14113.candidateSort_nuAmbiguous_appearances_and_verifications`:
  **Lemma 3.3** (`min-appearances-verifications`, `main.tex:345-364`), proving that for
  $\nu_+ + \nu_- < n$, both the literal and guarded algorithms incur exactly $n$ total
  appearances and $0$ verifications on every $\vec{\nu}$-ambiguous graph.
* `Papers.arxiv_2310_14113.guardedCandidateSort_vertexAppearances_le`: repaired
  **Lemma 3.4** (`deg=>verif`, `main.tex:366-373`), bounding each vertex's appearances under
  `StepPolicy.guarded` by $1 + \Delta_{\mathrm{in}}(x) + \Delta_{\mathrm{out}}(x)$.
* `Papers.arxiv_2310_14113.guardedCandidateSort_totalAppearances_bounds`: repaired
  **Proposition 3.5** (`monotonicity-appearances`, `main.tex:377-383`, anchored at a
  $\vec{\nu}$-ambiguous graph), proving $n \le \mathrm{app}(G) \le n + 2k$.
* `Papers.arxiv_2310_14113.guardedCandidateSort_verifications_le`: **Theorem 3.6**
  (`thm:general-result`, `main.tex:388-396`) for `StepPolicy.guarded`, proving at most $2k$
  exact verification queries and $\sum_t \log c_t \le n \log(1 + 2k/n) \le 2k$.
-/

public section

namespace Papers.arxiv_2310_14113

section CorrectnessInvariant

private structure SortInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (ℓ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (νPlus νMinus t : ℕ) (st : SortState n) : Prop where
  sum_sorted : st.sortedAsc + st.sortedDesc = t
  len_rounds : st.roundSizes.length = t
  unsorted_eq : st.unsorted =
    Finset.univ.filter fun x : Fin n ↦ st.sortedAsc < rank ℓ x ∧ rank ℓ x ≤ n - st.sortedDesc
  candAsc_sub : st.candAsc ⊆ st.unsorted
  candDesc_sub : st.candDesc ⊆ st.unsorted
  candAsc_prev : ∀ x ∈ st.candAsc,
    0 < st.sortedAsc ∧ ascThreshold n νPlus (st.sortedAsc - 1) ≤ simpleInDeg G x
  candDesc_prev : ∀ x ∈ st.candDesc,
    0 < st.sortedDesc ∧ descThreshold n νMinus (st.sortedDesc - 1) ≤ simpleOutDeg G x
  output_ok : ∀ i : Fin n, (i.val < st.sortedAsc ∨ n - st.sortedDesc ≤ i.val) →
    st.output i = some (σ i)

private lemma SortInv.candAsc_deg {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} {νPlus νMinus t : ℕ} {st : SortState n}
    (hInv : SortInv G ℓ σ νPlus νMinus t st) {x : Fin n} (hx : x ∈ st.candAsc) :
    ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G x := by
  have ⟨hpos, hdeg⟩ := hInv.candAsc_prev x hx
  have hmono : ascThreshold n νPlus st.sortedAsc ≤ ascThreshold n νPlus (st.sortedAsc - 1) := by
    rw [ascThreshold_eq, ascThreshold_eq]; omega
  exact le_trans hmono hdeg

private lemma SortInv.candDesc_deg {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} {νPlus νMinus t : ℕ} {st : SortState n}
    (hInv : SortInv G ℓ σ νPlus νMinus t st) {x : Fin n} (hx : x ∈ st.candDesc) :
    descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G x := by
  have ⟨hpos, hdeg⟩ := hInv.candDesc_prev x hx
  have hmono :
      descThreshold n νMinus st.sortedDesc ≤ descThreshold n νMinus (st.sortedDesc - 1) := by
    rw [descThreshold_eq, descThreshold_eq]; omega
  exact le_trans hmono hdeg

private lemma rank_perm_apply {n : ℕ} {ℓ : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (ℓ ∘ σ)) (i : Fin n) : rank ℓ (σ i) = i.val + 1 := by
  have hgt : IsGroundTruthOrdering ℓ ((finCongr (Fintype.card_fin n)).trans σ) :=
    (isGroundTruthOrdering_iff _ _).2 fun x y hxy ↦ hσ hxy
  have hr := hgt.rank_apply ((finCongr (Fintype.card_fin n)).symm i)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hr
  have hv : ((finCongr (Fintype.card_fin n)).symm i).val = i.val := rfl
  omega

private lemma existsUnique_fin_groundTruth {n : ℕ} {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) :
    ∃! σ : Equiv.Perm (Fin n), StrictMono (ℓ ∘ σ) := by
  rcases existsUnique_groundTruthOrdering hℓ with ⟨σ₀, hσ₀, huniq⟩
  let e := finCongr (Fintype.card_fin n)
  let σ : Equiv.Perm (Fin n) := e.symm.trans σ₀
  have hσ : StrictMono (ℓ ∘ σ) := fun i j hij ↦ (isGroundTruthOrdering_iff ℓ σ₀).1 hσ₀ hij
  refine ⟨σ, hσ, ?_⟩
  intro τ hτ
  have hτ₀ : IsGroundTruthOrdering ℓ (e.trans τ) :=
    (isGroundTruthOrdering_iff ℓ (e.trans τ)).2 fun i j hij ↦ hτ hij
  have heq := huniq (e.trans τ) hτ₀
  ext i
  have h1 : τ i = σ i := by
    have := congrArg (fun f : Fin (Fintype.card (Fin n)) ≃ Fin n ↦ f (e.symm i)) heq
    simpa [σ, Equiv.trans_apply] using this
  exact congrArg Fin.val h1

private lemma sortInv_init {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (ℓ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (νPlus νMinus : ℕ) :
    SortInv G ℓ σ νPlus νMinus 0 (initSortState n) where
  sum_sorted := by simp
  len_rounds := by simp
  unsorted_eq := by
    ext x
    simp only [initSortState_unsorted, Finset.mem_univ, Finset.mem_filter, true_and,
      initSortState_sortedAsc, initSortState_sortedDesc, Nat.sub_zero, true_iff]
    refine ⟨?_, ?_⟩
    · have := rank_pos ℓ x; omega
    · have := rank_le_card ℓ x; simpa using this
  candAsc_sub := by simp
  candDesc_sub := by simp
  candAsc_prev := by simp
  candDesc_prev := by simp
  output_ok := by
    intro i hi
    simp only [initSortState_sortedAsc, initSortState_sortedDesc, Nat.sub_zero] at hi
    omega

private lemma sortInv_step_asc {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus k t : ℕ} (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    (ht : t < n) {st : SortState n} (hInv : SortInv G ℓ σ νPlus νMinus t st)
    (nextProc : Process) :
    let xMin : Fin n := σ ⟨st.sortedAsc, by have := hInv.sum_sorted; omega⟩
    let S := newAscCandidates G νPlus st
    let pool := st.candAsc ∪ S
    xMin ∈ pool ∧
    (∀ y ∈ pool, ℓ xMin ≤ ℓ y) ∧
    (∀ y ∈ pool, ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G y) ∧
    pool ⊆ st.unsorted ∧
    SortInv G ℓ σ νPlus νMinus (t + 1) (runSubroutine G cmp νPlus νMinus .asc nextProc st) := by
  have hsum := hInv.sum_sorted
  let xMin : Fin n := σ ⟨st.sortedAsc, by omega⟩
  have hxMin_rank : rank ℓ xMin = st.sortedAsc + 1 := rank_perm_apply hσ ⟨st.sortedAsc, by omega⟩
  have hxMin_unsorted : xMin ∈ st.unsorted := by
    rw [hInv.unsorted_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hxMin_deg : ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G xMin := by
    rw [ascThreshold_eq]
    have hge := hG.simpleInDeg_ge hℓ xMin
    rw [Fintype.card_fin, hxMin_rank] at hge
    exact hge
  set S := newAscCandidates G νPlus st
  set pool := st.candAsc ∪ S
  have hxMin_mem : xMin ∈ pool := by
    by_cases hc : xMin ∈ st.candAsc
    · exact Finset.mem_union_left S hc
    · exact Finset.mem_union_right st.candAsc
        ((mem_newAscCandidates G νPlus st xMin).2 ⟨hxMin_unsorted, hc, hxMin_deg⟩)
  have hpool_sub : pool ⊆ st.unsorted := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · exact hInv.candAsc_sub h1
    · exact ((mem_newAscCandidates G νPlus st y).1 h2).1
  have hpool_deg : ∀ y ∈ pool, ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · exact hInv.candAsc_deg h1
    · exact ((mem_newAscCandidates G νPlus st y).1 h2).2.2
  have hxMin_min : ∀ y ∈ pool, ℓ xMin ≤ ℓ y := by
    intro y hy
    have hyU : y ∈ st.unsorted := hpool_sub hy
    rw [hInv.unsorted_eq] at hyU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyU
    by_cases heq : y = xMin
    · subst heq; exact le_rfl
    · have hlt : rank ℓ xMin < rank ℓ y := by
        have hne : rank ℓ xMin ≠ rank ℓ y := fun h ↦ heq (rank_injective hℓ h).symm
        omega
      exact le_of_lt ((rank_lt_rank_iff hℓ).1 hlt)
  have hrun := runSubroutine_asc_spec G hℓ hcmp νPlus νMinus nextProc st xMin hxMin_mem hxMin_min
  refine ⟨hxMin_mem, hxMin_min, hpool_deg, hpool_sub, ?_⟩
  rw [hrun]
  refine
    { sum_sorted := by dsimp only; omega
      len_rounds := by dsimp only; simp [hInv.len_rounds]
      unsorted_eq := by
        ext y
        dsimp only
        rw [Finset.mem_erase, hInv.unsorted_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, h1, h2⟩
          have hner : rank ℓ y ≠ rank ℓ xMin := fun h ↦ hne (rank_injective hℓ h)
          omega
        · rintro ⟨h1, h2⟩
          refine ⟨?_, by omega, h2⟩
          intro heq
          subst heq
          omega
      candAsc_sub := by
        intro y hy
        dsimp only at hy ⊢
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hpool_sub hy.2⟩
      candDesc_sub := by
        intro y hy
        dsimp only at hy ⊢
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hInv.candDesc_sub hy.2⟩
      candAsc_prev := by
        intro y hy
        dsimp only at hy ⊢
        refine ⟨by omega, ?_⟩
        simpa only [Nat.add_sub_cancel] using hpool_deg y (Finset.mem_of_mem_erase hy)
      candDesc_prev := by
        intro y hy
        dsimp only at hy ⊢
        exact hInv.candDesc_prev y (Finset.mem_of_mem_erase hy)
      output_ok := by
        intro i hi
        dsimp only at hi ⊢
        split_ifs with heq
        · congr 1
          have hi_eq : i = ⟨st.sortedAsc, by omega⟩ := Fin.ext heq
          rw [hi_eq]
        · exact hInv.output_ok i (by omega) }

private lemma sortInv_step_desc {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus k t : ℕ} (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    (ht : t < n) {st : SortState n} (hInv : SortInv G ℓ σ νPlus νMinus t st)
    (nextProc : Process) :
    let xMax : Fin n := σ ⟨n - 1 - st.sortedDesc, by have := hInv.sum_sorted; omega⟩
    let S := newDescCandidates G νMinus st
    let pool := st.candDesc ∪ S
    xMax ∈ pool ∧
    (∀ y ∈ pool, ℓ y ≤ ℓ xMax) ∧
    (∀ y ∈ pool, descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G y) ∧
    pool ⊆ st.unsorted ∧
    SortInv G ℓ σ νPlus νMinus (t + 1) (runSubroutine G cmp νPlus νMinus .desc nextProc st) := by
  have hsum := hInv.sum_sorted
  let xMax : Fin n := σ ⟨n - 1 - st.sortedDesc, by omega⟩
  have hxMax_rank : rank ℓ xMax = n - st.sortedDesc := by
    have hr := rank_perm_apply hσ ⟨n - 1 - st.sortedDesc, by omega⟩
    dsimp only [xMax] at hr ⊢
    omega
  have hxMax_unsorted : xMax ∈ st.unsorted := by
    rw [hInv.unsorted_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hxMax_deg : descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G xMax := by
    rw [descThreshold_eq]
    have hge := hG.simpleOutDeg_ge hℓ xMax
    rw [hxMax_rank] at hge
    have heq : n - st.sortedDesc - 1 - νMinus = n - (st.sortedDesc + 1) - νMinus := by omega
    rwa [heq] at hge
  set S := newDescCandidates G νMinus st
  set pool := st.candDesc ∪ S
  have hxMax_mem : xMax ∈ pool := by
    by_cases hc : xMax ∈ st.candDesc
    · exact Finset.mem_union_left S hc
    · exact Finset.mem_union_right st.candDesc
        ((mem_newDescCandidates G νMinus st xMax).2 ⟨hxMax_unsorted, hc, hxMax_deg⟩)
  have hpool_sub : pool ⊆ st.unsorted := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · exact hInv.candDesc_sub h1
    · exact ((mem_newDescCandidates G νMinus st y).1 h2).1
  have hpool_deg : ∀ y ∈ pool, descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · exact hInv.candDesc_deg h1
    · exact ((mem_newDescCandidates G νMinus st y).1 h2).2.2
  have hxMax_max : ∀ y ∈ pool, ℓ y ≤ ℓ xMax := by
    intro y hy
    have hyU : y ∈ st.unsorted := hpool_sub hy
    rw [hInv.unsorted_eq] at hyU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyU
    by_cases heq : y = xMax
    · subst heq; exact le_rfl
    · have hlt : rank ℓ y < rank ℓ xMax := by
        have hne : rank ℓ y ≠ rank ℓ xMax := fun h ↦ heq (rank_injective hℓ h)
        omega
      exact le_of_lt ((rank_lt_rank_iff hℓ).1 hlt)
  have hrun := runSubroutine_desc_spec G hℓ hcmp νPlus νMinus nextProc st xMax hxMax_mem hxMax_max
  refine ⟨hxMax_mem, hxMax_max, hpool_deg, hpool_sub, ?_⟩
  rw [hrun]
  refine
    { sum_sorted := by dsimp only; omega
      len_rounds := by dsimp only; simp [hInv.len_rounds]
      unsorted_eq := by
        ext y
        dsimp only
        rw [Finset.mem_erase, hInv.unsorted_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, h1, h2⟩
          have hner : rank ℓ y ≠ rank ℓ xMax := fun h ↦ hne (rank_injective hℓ h)
          omega
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, by omega⟩
          intro heq
          subst heq
          omega
      candAsc_sub := by
        intro y hy
        dsimp only at hy ⊢
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hInv.candAsc_sub hy.2⟩
      candDesc_sub := by
        intro y hy
        dsimp only at hy ⊢
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hpool_sub hy.2⟩
      candAsc_prev := by
        intro y hy
        dsimp only at hy ⊢
        exact hInv.candAsc_prev y (Finset.mem_of_mem_erase hy)
      candDesc_prev := by
        intro y hy
        dsimp only at hy ⊢
        refine ⟨by omega, ?_⟩
        simpa only [Nat.add_sub_cancel] using hpool_deg y (Finset.mem_of_mem_erase hy)
      output_ok := by
        intro i hi
        dsimp only at hi ⊢
        split_ifs with heq
        · congr 1
          have hi_eq : i = ⟨n - 1 - st.sortedDesc, by omega⟩ := Fin.ext heq
          rw [hi_eq]
        · exact hInv.output_ok i (by omega) }

private lemma sortInv_of_steps {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus k : ℕ} (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    (policy : StepPolicy) :
    ∀ t ≤ n, SortInv G ℓ σ νPlus νMinus t
      (candidateSortSteps G cmp νPlus νMinus policy t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [candidateSortSteps_zero]
    exact sortInv_init G ℓ σ νPlus νMinus
  | succ m ih =>
    intro hm
    have hInv := ih (by omega)
    set st := candidateSortSteps G cmp νPlus νMinus policy m
    have hne : st.unsorted ≠ ∅ := by
      have hsum := hInv.sum_sorted
      let xMin : Fin n := σ ⟨st.sortedAsc, by omega⟩
      have hx : xMin ∈ st.unsorted := by
        rw [hInv.unsorted_eq]
        have hr : rank ℓ xMin = st.sortedAsc + 1 := by
          simpa [xMin] using rank_perm_apply hσ ⟨st.sortedAsc, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact Finset.ne_empty_of_mem hx
    rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G cmp νPlus νMinus policy hne]
    dsimp only
    cases hc : (chooseProcess G νPlus νMinus policy st).1 with
    | asc =>
      exact (sortInv_step_asc hℓ hcmp hσ hG (by omega) hInv _).2.2.2.2
    | desc =>
      exact (sortInv_step_desc hℓ hcmp hσ hG (by omega) hInv _).2.2.2.2

/-- **Theorem 3.1** (`algo-correct`, `main.tex:322-335`): for BOTH `StepPolicy.literal` and
`StepPolicy.guarded`, `CandidateSort` returns the exact ground-truth ordering `σ` for every
tournament graph obtained from a `(νPlus, νMinus)`-ambiguous graph by switching any number `k`
of two-cycles to simple edges (and in particular for every `(νPlus, νMinus)`-ambiguous graph). -/
theorem candidateSort_correct {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus k : ℕ} (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    (policy : StepPolicy) :
    (∀ i : Fin n, candidateSortOutput G cmp νPlus νMinus policy i = σ i) ∧
    (candidateSortState G cmp νPlus νMinus policy).unsorted = ∅ ∧
    (candidateSortState G cmp νPlus νMinus policy).roundSizes.length = n := by
  have hInv := sortInv_of_steps hℓ hcmp hσ hG policy n le_rfl
  rw [← candidateSortState_eq] at hInv
  refine ⟨?_, ?_, hInv.len_rounds⟩
  · intro i
    rw [candidateSortOutput_eq]
    have hsum := hInv.sum_sorted
    have hout := hInv.output_ok i (by omega)
    simp [hout]
  · ext x
    rw [hInv.unsorted_eq]
    have hsum := hInv.sum_sorted
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega

/-- Specialization of **Theorem 3.1** (`algo-correct`) to `(νPlus, νMinus)`-ambiguous graphs. -/
theorem candidateSort_correct_of_isNuAmbiguous {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus : ℕ} (hG : IsNuAmbiguous G ℓ νPlus νMinus)
    (policy : StepPolicy) :
    ∀ i : Fin n, candidateSortOutput G cmp νPlus νMinus policy i = σ i :=
  (candidateSort_correct hℓ hcmp hσ (HasKAmbiguousSimpleEdges.of_isNuAmbiguous hG) policy).1

private lemma card_subset_rank_Icc {n : ℕ} {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ)
    (s : Finset (Fin n)) (lo hi : ℕ) (hs : ∀ x ∈ s, lo ≤ rank ℓ x ∧ rank ℓ x ≤ hi) :
    s.card ≤ hi + 1 - lo := by
  have hinj : Set.InjOn (rank ℓ) (s : Set (Fin n)) := fun a _ b _ h ↦ rank_injective hℓ h
  have hsub : s.image (rank ℓ) ⊆ Finset.Icc lo hi := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.2 (hs x hx)
  calc s.card = (s.image (rank ℓ)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
    _ = hi + 1 - lo := Nat.card_Icc lo hi

/-- Candidate heap size invariant (`main.tex:320`): at every step `t ≤ n`, both candidate heaps
$C_A$ and $C_D$ have cardinality at most $\nu_+ + \nu_-$. -/
theorem candidateSortSteps_heap_card_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {νPlus νMinus k : ℕ} (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    (policy : StepPolicy) (t : ℕ) (ht : t ≤ n) :
    let st := candidateSortSteps G cmp νPlus νMinus policy t
    st.candAsc.card ≤ νPlus + νMinus ∧ st.candDesc.card ≤ νPlus + νMinus := by
  classical
  rcases existsUnique_fin_groundTruth hℓ with ⟨σ, hσ, _⟩
  have hInv := sortInv_of_steps hℓ hcmp hσ hG policy t ht
  rcases (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).1 hG with ⟨H, hH, hsw⟩
  set st := candidateSortSteps G cmp νPlus νMinus policy t
  have hminNu : min νPlus (n - 1) = min νMinus (n - 1) := by
    simpa using hH.min_nu_eq hℓ
  have hinc_bound : ∀ x : Fin n,
      simpleInDeg G x ≤ simpleInDeg H x + min (rank ℓ x - 1) νPlus + min (n - rank ℓ x) νMinus ∧
      simpleOutDeg G x ≤
        simpleOutDeg H x + min (rank ℓ x - 1) νPlus + min (n - rank ℓ x) νMinus := by
    intro x
    have htc_all : ({y : Fin n | IsTwoCycle H y x}).ncard ≤
        min (rank ℓ x - 1) νPlus + min (n - rank ℓ x) νMinus := by
      have hsub : {y : Fin n | IsTwoCycle H y x} ⊆
          {y : Fin n | ℓ y < ℓ x ∧ H.Adj y x} ∪ {y : Fin n | ℓ x < ℓ y ∧ H.Adj x y} := by
        intro y hy
        have hy' := (isTwoCycle_iff H y x).1 hy
        rcases lt_trichotomy (ℓ y) (ℓ x) with hlt | heq | hgt
        · exact Or.inl ⟨hlt, hy'.2.1⟩
        · exact absurd (hℓ heq) hy'.1
        · exact Or.inr ⟨hgt, hy'.2.2⟩
      calc ({y : Fin n | IsTwoCycle H y x}).ncard
          ≤ ({y : Fin n | ℓ y < ℓ x ∧ H.Adj y x} ∪
              {y : Fin n | ℓ x < ℓ y ∧ H.Adj x y}).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ ({y : Fin n | ℓ y < ℓ x ∧ H.Adj y x}).ncard +
              ({y : Fin n | ℓ x < ℓ y ∧ H.Adj x y}).ncard :=
            Set.ncard_union_le _ _
        _ = min (rank ℓ x - 1) νPlus + min (n - rank ℓ x) νMinus := by
            rw [hH.twoCycle_lt_card x, hH.twoCycle_gt_card x, Fintype.card_fin]
    have h1 : ({y : Fin n | IsTwoCycle H y x ∧ IsSimpleEdge G y x}).ncard ≤
        ({y : Fin n | IsTwoCycle H y x}).ncard :=
      Set.ncard_le_ncard (fun _ hy ↦ hy.1) (Set.toFinite _)
    have h2 : ({y : Fin n | IsTwoCycle H x y ∧ IsSimpleEdge G x y}).ncard ≤
        ({y : Fin n | IsTwoCycle H y x}).ncard :=
      Set.ncard_le_ncard (fun _ hy ↦ hy.1.symm) (Set.toFinite _)
    rw [hsw.simpleInDeg_eq_add x, hsw.simpleOutDeg_eq_add x]
    omega
  constructor
  · by_cases hemp : st.candAsc = ∅
    · simp [hemp]
    · rcases Finset.nonempty_iff_ne_empty.2 hemp with ⟨x₀, hx₀⟩
      have hposAsc : 0 < st.sortedAsc := (hInv.candAsc_prev x₀ hx₀).1
      by_cases hth : 0 < ascThreshold n νPlus (st.sortedAsc - 1)
      · rw [ascThreshold_eq] at hth
        have hcard := card_subset_rank_Icc hℓ st.candAsc (st.sortedAsc + 1)
          (st.sortedAsc + νPlus + νMinus) (fun x hx ↦ by
            have hxU := hInv.candAsc_sub hx
            rw [hInv.unsorted_eq] at hxU
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxU
            have hdeg := (hInv.candAsc_prev x hx).2
            rw [ascThreshold_eq] at hdeg
            have hub := (hinc_bound x).1
            have hHdeg := hH.simpleInDeg_eq hℓ x
            rw [Fintype.card_fin] at hHdeg
            omega)
        omega
      · rw [ascThreshold_eq] at hth
        have hcard := card_subset_rank_Icc hℓ st.candAsc (st.sortedAsc + 1) n (fun x hx ↦ by
          have hxU := hInv.candAsc_sub hx
          rw [hInv.unsorted_eq] at hxU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxU
          omega)
        omega
  · by_cases hemp : st.candDesc = ∅
    · simp [hemp]
    · rcases Finset.nonempty_iff_ne_empty.2 hemp with ⟨x₀, hx₀⟩
      have hposDesc : 0 < st.sortedDesc := (hInv.candDesc_prev x₀ hx₀).1
      by_cases hth : 0 < descThreshold n νMinus (st.sortedDesc - 1)
      · rw [descThreshold_eq] at hth
        have hcard := card_subset_rank_Icc hℓ st.candDesc
          (n - st.sortedDesc + 1 - (νPlus + νMinus)) (n - st.sortedDesc) (fun x hx ↦ by
            have hxU := hInv.candDesc_sub hx
            rw [hInv.unsorted_eq] at hxU
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxU
            have hdeg := (hInv.candDesc_prev x hx).2
            rw [descThreshold_eq] at hdeg
            have hub := (hinc_bound x).2
            have hHdeg := hH.simpleOutDeg_eq hℓ x
            omega)
        omega
      · rw [descThreshold_eq] at hth
        have hcard := card_subset_rank_Icc hℓ st.candDesc 1 (n - st.sortedDesc) (fun x hx ↦ by
          have hxU := hInv.candDesc_sub hx
          rw [hInv.unsorted_eq] at hxU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxU
          omega)
        omega

end CorrectnessInvariant

section ZeroVerificationNuAmbiguous

/-- **Lemma 3.3** (`min-appearances-verifications`, `main.tex:345-364`): let $\nu_- + \nu_+ < n$.
In any $\vec{\nu}$-ambiguous tournament graph, under BOTH `StepPolicy.literal` and
`StepPolicy.guarded`, the number of total appearances is $n$ and the number of verifications is
$0$. -/
theorem candidateSort_nuAmbiguous_appearances_and_verifications {n : ℕ}
    {G : Digraph (Fin n)} [DecidableRel G.Adj] {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ)
    {cmp : Fin n → Fin n → Bool} (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {νPlus νMinus : ℕ} (hnu : νPlus + νMinus < n) (hG : IsNuAmbiguous G ℓ νPlus νMinus)
    (policy : StepPolicy) :
    totalAppearances (candidateSortState G cmp νPlus νMinus policy) = n ∧
    (candidateSortState G cmp νPlus νMinus policy).verifications = 0 := by
  rcases existsUnique_fin_groundTruth hℓ with ⟨σ, hσ, _⟩
  have hhas := HasKAmbiguousSimpleEdges.of_isNuAmbiguous hG
  have hstep : ∀ t ≤ n,
      let st := candidateSortSteps G cmp νPlus νMinus policy t
      st.candAsc = ∅ ∧ st.candDesc = ∅ ∧ st.verifications = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hPrev := ih (by omega)
      have hInv := sortInv_of_steps hℓ hcmp hσ hhas policy m (by omega)
      set st := candidateSortSteps G cmp νPlus νMinus policy m
      have hsum := hInv.sum_sorted
      have hca : st.candAsc = ∅ := hPrev.1
      have hcd : st.candDesc = ∅ := hPrev.2.1
      have hver : st.verifications = 0 := hPrev.2.2
      let xMin : Fin n := σ ⟨st.sortedAsc, by omega⟩
      let xMax : Fin n := σ ⟨n - 1 - st.sortedDesc, by omega⟩
      have hxMin_rank : rank ℓ xMin = st.sortedAsc + 1 := by
        simpa [xMin] using rank_perm_apply hσ ⟨st.sortedAsc, by omega⟩
      have hxMax_rank : rank ℓ xMax = n - st.sortedDesc := by
        have hr : rank ℓ xMax = (n - 1 - st.sortedDesc) + 1 := by
          simpa [xMax] using rank_perm_apply hσ ⟨n - 1 - st.sortedDesc, by omega⟩
        omega
      have hne : st.unsorted ≠ ∅ := by
        have hx : xMin ∈ st.unsorted := by
          rw [hInv.unsorted_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        exact Finset.ne_empty_of_mem hx
      -- Show that at least one of the two candidate pools has size 1!
      have hPoolAsc_one_of_pos : 0 < ascThreshold n νPlus st.sortedAsc →
          st.candAsc ∪ newAscCandidates G νPlus st = {xMin} := by
        intro hpos
        rw [hca, Finset.empty_union]
        ext y
        rw [mem_newAscCandidates, hInv.unsorted_eq, hca]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          not_false_eq_true, Finset.mem_singleton]
        rw [ascThreshold_eq] at hpos ⊢
        rw [hG.simpleInDeg_eq hℓ y, Fintype.card_fin]
        constructor
        · rintro ⟨⟨h1, _⟩, hdeg⟩
          exact rank_injective hℓ (by omega)
        · rintro rfl
          omega
      have hPoolDesc_one_of_pos : 0 < descThreshold n νMinus st.sortedDesc →
          st.candDesc ∪ newDescCandidates G νMinus st = {xMax} := by
        intro hpos
        rw [hcd, Finset.empty_union]
        ext y
        rw [mem_newDescCandidates, hInv.unsorted_eq, hcd]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          not_false_eq_true, Finset.mem_singleton]
        rw [descThreshold_eq] at hpos ⊢
        rw [hG.simpleOutDeg_eq hℓ y]
        constructor
        · rintro ⟨⟨_, h2⟩, hdeg⟩
          exact rank_injective hℓ (by omega)
        · rintro rfl
          omega
      have hPool_one_of_last : m = n - 1 →
          (st.candAsc ∪ newAscCandidates G νPlus st = {xMin} ∧
           st.candDesc ∪ newDescCandidates G νMinus st = {xMax}) := by
        intro hlast
        have hstepA := sortInv_step_asc hℓ hcmp hσ hhas (by omega) hInv .asc
        have hstepD := sortInv_step_desc hℓ hcmp hσ hhas (by omega) hInv .desc
        have hu_singA : st.unsorted = {xMin} := by
          ext y
          rw [hInv.unsorted_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hy; exact rank_injective hℓ (by omega)
          · rintro rfl; omega
        have hu_singD : st.unsorted = {xMax} := by
          ext y
          rw [hInv.unsorted_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hy; exact rank_injective hℓ (by omega)
          · rintro rfl; omega
        constructor
        · exact Finset.Subset.antisymm (hstepA.2.2.2.1.trans (by rw [hu_singA]))
            (Finset.singleton_subset_iff.2 hstepA.1)
        · exact Finset.Subset.antisymm (hstepD.2.2.2.1.trans (by rw [hu_singD]))
            (Finset.singleton_subset_iff.2 hstepD.1)
      have horOne :
          (st.candAsc ∪ newAscCandidates G νPlus st).card = 1 ∨
          (st.candDesc ∪ newDescCandidates G νMinus st).card = 1 := by
        by_cases hlast : m = n - 1
        · left; rw [(hPool_one_of_last hlast).1, Finset.card_singleton]
        · by_cases hA : 0 < ascThreshold n νPlus st.sortedAsc
          · left; rw [hPoolAsc_one_of_pos hA, Finset.card_singleton]
          · right
            have hD : 0 < descThreshold n νMinus st.sortedDesc := by
              rw [ascThreshold_eq] at hA
              rw [descThreshold_eq]
              omega
            rw [hPoolDesc_one_of_pos hD, Finset.card_singleton]
      -- Whenever at least one pool has size 1, `chooseProcess` MUST select a size-1 pool!
      rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G cmp νPlus νMinus policy hne]
      have hcardA := card_union_newAscCandidates G νPlus st
      have hcardD := card_union_newDescCandidates G νMinus st
      by_cases hcur :
          (match st.proc with
            | .asc => st.candAsc.card + (newAscCandidates G νPlus st).card
            | .desc => st.candDesc.card + (newDescCandidates G νMinus st).card) = 1
      · rw [chooseProcess_eq_of_cur_one G νPlus νMinus policy st hcur]
        cases hp : st.proc with
        | asc =>
          simp only [hp] at hcur
          have hsz : (st.candAsc ∪ newAscCandidates G νPlus st).card = 1 := by omega
          have hstepA := sortInv_step_asc hℓ hcmp hσ hhas (by omega) hInv .asc
          rw [runSubroutine_asc_spec G hℓ hcmp νPlus νMinus .asc st xMin hstepA.1 hstepA.2.1]
          have hpoolEq : st.candAsc ∪ newAscCandidates G νPlus st = {xMin} :=
            Finset.card_eq_one.1 hsz |>.elim fun z hz ↦ by
              have hxz : xMin = z := Finset.mem_singleton.1 (hz ▸ hstepA.1)
              rw [hz, hxz]
          simp [hpoolEq, hcd, hver]
        | desc =>
          simp only [hp] at hcur
          have hsz : (st.candDesc ∪ newDescCandidates G νMinus st).card = 1 := by omega
          have hstepD := sortInv_step_desc hℓ hcmp hσ hhas (by omega) hInv .desc
          rw [runSubroutine_desc_spec G hℓ hcmp νPlus νMinus .desc st xMax hstepD.1 hstepD.2.1]
          have hpoolEq : st.candDesc ∪ newDescCandidates G νMinus st = {xMax} :=
            Finset.card_eq_one.1 hsz |>.elim fun z hz ↦ by
              have hxz : xMax = z := Finset.mem_singleton.1 (hz ▸ hstepD.1)
              rw [hz, hxz]
          simp [hpoolEq, hca, hver]
      · have hopp :
            (match st.proc with
              | .asc => st.candDesc.card + (newDescCandidates G νMinus st).card
              | .desc => st.candAsc.card + (newAscCandidates G νPlus st).card) = 1 := by
          cases hp : st.proc <;> simp only [hp] at hcur ⊢ <;> omega
        rw [chooseProcess_eq_of_opp_one G νPlus νMinus policy st hcur hopp]
        cases hp : st.proc with
        | asc =>
          simp only [hp] at hopp
          have hsz : (st.candDesc ∪ newDescCandidates G νMinus st).card = 1 := by omega
          have hstepD := sortInv_step_desc hℓ hcmp hσ hhas (by omega) hInv .desc
          rw [Process.opp_asc]
          rw [runSubroutine_desc_spec G hℓ hcmp νPlus νMinus .desc st xMax hstepD.1 hstepD.2.1]
          have hpoolEq : st.candDesc ∪ newDescCandidates G νMinus st = {xMax} :=
            Finset.card_eq_one.1 hsz |>.elim fun z hz ↦ by
              have hxz : xMax = z := Finset.mem_singleton.1 (hz ▸ hstepD.1)
              rw [hz, hxz]
          simp [hpoolEq, hca, hver]
        | desc =>
          simp only [hp] at hopp
          have hsz : (st.candAsc ∪ newAscCandidates G νPlus st).card = 1 := by omega
          have hstepA := sortInv_step_asc hℓ hcmp hσ hhas (by omega) hInv .asc
          rw [Process.opp_desc]
          rw [runSubroutine_asc_spec G hℓ hcmp νPlus νMinus .asc st xMin hstepA.1 hstepA.2.1]
          have hpoolEq : st.candAsc ∪ newAscCandidates G νPlus st = {xMin} :=
            Finset.card_eq_one.1 hsz |>.elim fun z hz ↦ by
              have hxz : xMin = z := Finset.mem_singleton.1 (hz ▸ hstepA.1)
              rw [hz, hxz]
          simp [hpoolEq, hcd, hver]
  have hfin := hstep n le_rfl
  rw [← candidateSortState_eq] at hfin
  have hlen := (candidateSort_correct hℓ hcmp hσ hhas policy).2.2
  have hacc := candidateSort_verifications_add_rounds G cmp νPlus νMinus policy
  refine ⟨by omega, hfin.2.2⟩

end ZeroVerificationNuAmbiguous

section GuardedBounds

private lemma guarded_step_asc_app_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ)
    {cmp : Fin n → Fin n → Bool} (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus k t : ℕ} (hnu : νPlus + νMinus < n)
    (hhas : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    {st : SortState n} (hInv : SortInv G ℓ σ νPlus νMinus t st)
    (hlt : st.sortedAsc + st.sortedDesc < n)
    (hch : (chooseProcess G νPlus νMinus .guarded st).1 = .asc)
    (x : Fin n) {Δin BA LA : ℕ}
    (hDegInG : simpleInDeg G x = (n - rank ℓ x - νPlus) + Δin)
    (hBA : BA = min (rank ℓ x - 1) (n - νPlus - 1)) (hLA : LA = BA - Δin)
    (hprev : st.appAsc x ≤ (if rank ℓ x ≤ st.sortedAsc then 1 else 0) +
      (min st.sortedAsc BA - LA)) :
    let st' := runSubroutine G cmp νPlus νMinus .asc
      (chooseProcess G νPlus νMinus .guarded st).2 st
    st'.appAsc x ≤ (if rank ℓ x ≤ st'.sortedAsc then 1 else 0) +
      (min st'.sortedAsc BA - LA) ∧
    st'.appDesc x = st.appDesc x := by
  let xMin : Fin n := σ ⟨st.sortedAsc, by omega⟩
  have hxMin_rank : rank ℓ xMin = st.sortedAsc + 1 := by
    simpa [xMin] using rank_perm_apply hσ ⟨st.sortedAsc, by omega⟩
  have hstepA := sortInv_step_asc hℓ hcmp hσ hhas (by have := hInv.sum_sorted; omega) hInv
    (chooseProcess G νPlus νMinus .guarded st).2
  dsimp only
  rw [runSubroutine_asc_spec G hℓ hcmp νPlus νMinus _ st xMin hstepA.1 hstepA.2.1]
  dsimp only
  refine ⟨?_, rfl⟩
  by_cases hxpool : x ∈ st.candAsc ∪ newAscCandidates G νPlus st
  · simp only [hxpool, ↓reduceIte]
    by_cases hxeq : x = xMin
    · have hrx : rank ℓ x = st.sortedAsc + 1 := by rw [hxeq]; exact hxMin_rank
      have hr1 : ¬(rank ℓ x ≤ st.sortedAsc) := by omega
      have hr2 : rank ℓ x ≤ st.sortedAsc + 1 := by omega
      simp only [hr1, ↓reduceIte, zero_add] at hprev
      simp only [hr2, ↓reduceIte]
      have hmonoMin : min st.sortedAsc BA - LA ≤ min (st.sortedAsc + 1) BA - LA := by omega
      omega
    · have hcard_ge2 : 2 ≤ (st.candAsc ∪ newAscCandidates G νPlus st).card := by
        have hpair : ({x, xMin} : Finset (Fin n)) ⊆
            st.candAsc ∪ newAscCandidates G νPlus st := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact hxpool
          · rw [Finset.mem_singleton.1 hz']; exact hstepA.1
        have hpc : ({x, xMin} : Finset (Fin n)).card = 2 := Finset.card_pair hxeq
        calc 2 = ({x, xMin} : Finset (Fin n)).card := hpc.symm
          _ ≤ (st.candAsc ∪ newAscCandidates G νPlus st).card := Finset.card_le_card hpair
      have hxU : x ∈ st.unsorted := hstepA.2.2.2.1 hxpool
      rw [hInv.unsorted_eq] at hxU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxU
      have hner : rank ℓ x ≠ st.sortedAsc + 1 := fun h ↦
        hxeq (rank_injective hℓ (h.trans hxMin_rank.symm))
      have hth_or : 0 < ascThreshold n νPlus st.sortedAsc ∨
          0 < descThreshold n νMinus st.sortedDesc := by
        rw [ascThreshold_eq, descThreshold_eq]
        omega
      have hguard := (chooseProcess_guarded_spec G νPlus νMinus st hth_or).1 hch
      have hthPos : 0 < ascThreshold n νPlus st.sortedAsc := by
        rcases hguard with h1 | hpos
        · omega
        · exact hpos
      have hxDeg : ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G x :=
        hstepA.2.2.1 x hxpool
      rw [ascThreshold_eq] at hthPos hxDeg
      have h1 : st.sortedAsc < BA := by omega
      have h2 : LA ≤ st.sortedAsc := by omega
      have hinc : min (st.sortedAsc + 1) BA - LA = (min st.sortedAsc BA - LA) + 1 := by omega
      have hmono1 : (if rank ℓ x ≤ st.sortedAsc then 1 else 0) ≤
          (if rank ℓ x ≤ st.sortedAsc + 1 then 1 else 0) := by
        split_ifs <;> omega
      omega
  · simp only [hxpool, ↓reduceIte, add_zero]
    have hmono1 : (if rank ℓ x ≤ st.sortedAsc then 1 else 0) ≤
        (if rank ℓ x ≤ st.sortedAsc + 1 then 1 else 0) := by
      split_ifs <;> omega
    have hmonoMin : min st.sortedAsc BA - LA ≤ min (st.sortedAsc + 1) BA - LA := by omega
    omega

private lemma guarded_step_desc_app_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ)
    {cmp : Fin n → Fin n → Bool} (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (ℓ ∘ σ))
    {νPlus νMinus k t : ℕ} (hnu : νPlus + νMinus < n)
    (hhas : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k)
    {st : SortState n} (hInv : SortInv G ℓ σ νPlus νMinus t st)
    (hlt : st.sortedAsc + st.sortedDesc < n)
    (hch : (chooseProcess G νPlus νMinus .guarded st).1 = .desc)
    (x : Fin n) {Δout BD LD : ℕ}
    (hDegOutG : simpleOutDeg G x = (rank ℓ x - 1 - νMinus) + Δout)
    (hBD : BD = min (n - rank ℓ x) (n - νMinus - 1)) (hLD : LD = BD - Δout)
    (hprev : st.appDesc x ≤ (if n - st.sortedDesc < rank ℓ x then 1 else 0) +
      (min st.sortedDesc BD - LD)) :
    let st' := runSubroutine G cmp νPlus νMinus .desc
      (chooseProcess G νPlus νMinus .guarded st).2 st
    st'.appAsc x = st.appAsc x ∧
    st'.appDesc x ≤ (if n - st'.sortedDesc < rank ℓ x then 1 else 0) +
      (min st'.sortedDesc BD - LD) := by
  let xMax : Fin n := σ ⟨n - 1 - st.sortedDesc, by omega⟩
  have hxMax_rank : rank ℓ xMax = n - st.sortedDesc := by
    have hr : rank ℓ xMax = (n - 1 - st.sortedDesc) + 1 := by
      simpa [xMax] using rank_perm_apply hσ ⟨n - 1 - st.sortedDesc, by omega⟩
    omega
  have hstepD := sortInv_step_desc hℓ hcmp hσ hhas (by have := hInv.sum_sorted; omega) hInv
    (chooseProcess G νPlus νMinus .guarded st).2
  dsimp only
  rw [runSubroutine_desc_spec G hℓ hcmp νPlus νMinus _ st xMax hstepD.1 hstepD.2.1]
  dsimp only
  refine ⟨rfl, ?_⟩
  by_cases hxpool : x ∈ st.candDesc ∪ newDescCandidates G νMinus st
  · simp only [hxpool, ↓reduceIte]
    by_cases hxeq : x = xMax
    · have hrx : rank ℓ x = n - st.sortedDesc := by rw [hxeq]; exact hxMax_rank
      have hr1 : ¬(n - st.sortedDesc < rank ℓ x) := by omega
      have hr2 : n - (st.sortedDesc + 1) < rank ℓ x := by omega
      simp only [hr1, ↓reduceIte, zero_add] at hprev
      simp only [hr2, ↓reduceIte]
      have hmonoMin : min st.sortedDesc BD - LD ≤ min (st.sortedDesc + 1) BD - LD := by omega
      omega
    · have hcard_ge2 : 2 ≤ (st.candDesc ∪ newDescCandidates G νMinus st).card := by
        have hpair : ({x, xMax} : Finset (Fin n)) ⊆
            st.candDesc ∪ newDescCandidates G νMinus st := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact hxpool
          · rw [Finset.mem_singleton.1 hz']; exact hstepD.1
        have hpc : ({x, xMax} : Finset (Fin n)).card = 2 := Finset.card_pair hxeq
        calc 2 = ({x, xMax} : Finset (Fin n)).card := hpc.symm
          _ ≤ (st.candDesc ∪ newDescCandidates G νMinus st).card := Finset.card_le_card hpair
      have hxU : x ∈ st.unsorted := hstepD.2.2.2.1 hxpool
      rw [hInv.unsorted_eq] at hxU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxU
      have hner : rank ℓ x ≠ n - st.sortedDesc := fun h ↦
        hxeq (rank_injective hℓ (h.trans hxMax_rank.symm))
      have hth_or : 0 < ascThreshold n νPlus st.sortedAsc ∨
          0 < descThreshold n νMinus st.sortedDesc := by
        rw [ascThreshold_eq, descThreshold_eq]
        omega
      have hguard := (chooseProcess_guarded_spec G νPlus νMinus st hth_or).2 hch
      have hthPos : 0 < descThreshold n νMinus st.sortedDesc := by
        rcases hguard with h1 | hpos
        · omega
        · exact hpos
      have hxDeg : descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G x :=
        hstepD.2.2.1 x hxpool
      rw [descThreshold_eq] at hthPos hxDeg
      have h1 : st.sortedDesc < BD := by omega
      have h2 : LD ≤ st.sortedDesc := by omega
      have hinc : min (st.sortedDesc + 1) BD - LD = (min st.sortedDesc BD - LD) + 1 := by omega
      have hmono1 : (if n - st.sortedDesc < rank ℓ x then 1 else 0) ≤
          (if n - (st.sortedDesc + 1) < rank ℓ x then 1 else 0) := by
        split_ifs <;> omega
      omega
  · simp only [hxpool, ↓reduceIte, add_zero]
    have hmono1 : (if n - st.sortedDesc < rank ℓ x then 1 else 0) ≤
        (if n - (st.sortedDesc + 1) < rank ℓ x then 1 else 0) := by
      split_ifs <;> omega
    have hmonoMin : min st.sortedDesc BD - LD ≤ min (st.sortedDesc + 1) BD - LD := by omega
    omega

/-- Repaired **Lemma 3.4** (`deg=>verif`, `main.tex:366-373`): under `StepPolicy.guarded`, if
`νPlus + νMinus < n` and `G` is obtained from a `(νPlus, νMinus)`-ambiguous graph `H` by
switching `k` two-cycles to simple edges, then every vertex `x` makes at most
$1 + (d_{\mathrm{in}}^G(x) - d_{\mathrm{in}}^H(x))
  + (d_{\mathrm{out}}^G(x) - d_{\mathrm{out}}^H(x))$
total appearances. -/
theorem guardedCandidateSort_vertexAppearances_le {n : ℕ} {H G : Digraph (Fin n)}
    [DecidableRel H.Adj] [DecidableRel G.Adj] {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ)
    {cmp : Fin n → Fin n → Bool} (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {νPlus νMinus k : ℕ} (hnu : νPlus + νMinus < n)
    (hH : IsNuAmbiguous H ℓ νPlus νMinus) (hsw : ObtainedBySwitching H G k) (x : Fin n) :
    vertexAppearances (candidateSortState G cmp νPlus νMinus .guarded) x ≤
      1 + (simpleInDeg G x - simpleInDeg H x) + (simpleOutDeg G x - simpleOutDeg H x) := by
  rcases existsUnique_fin_groundTruth hℓ with ⟨σ, hσ, _⟩
  have hhas : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k :=
    (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).2 ⟨H, hH, hsw⟩
  set Δin : ℕ := simpleInDeg G x - simpleInDeg H x
  set Δout : ℕ := simpleOutDeg G x - simpleOutDeg H x
  have hDegInG : simpleInDeg G x = (n - rank ℓ x - νPlus) + Δin := by
    have hle := hsw.simpleInDeg_le x
    have hHeq := hH.simpleInDeg_eq hℓ x
    rw [Fintype.card_fin] at hHeq
    omega
  have hDegOutG : simpleOutDeg G x = (rank ℓ x - 1 - νMinus) + Δout := by
    have hle := hsw.simpleOutDeg_le x
    have hHeq := hH.simpleOutDeg_eq hℓ x
    omega
  set BA : ℕ := min (rank ℓ x - 1) (n - νPlus - 1)
  set LA : ℕ := BA - Δin
  set BD : ℕ := min (n - rank ℓ x) (n - νMinus - 1)
  set LD : ℕ := BD - Δout
  have hstep : ∀ t ≤ n,
      let st := candidateSortSteps G cmp νPlus νMinus .guarded t
      st.appAsc x ≤ (if rank ℓ x ≤ st.sortedAsc then 1 else 0) + (min st.sortedAsc BA - LA) ∧
      st.appDesc x ≤ (if n - st.sortedDesc < rank ℓ x then 1 else 0) +
        (min st.sortedDesc BD - LD) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hPrev := ih (by omega)
      have hInv := sortInv_of_steps hℓ hcmp hσ hhas .guarded m (by omega)
      set st := candidateSortSteps G cmp νPlus νMinus .guarded m
      have hsum := hInv.sum_sorted
      have hne : st.unsorted ≠ ∅ := by
        let xMin : Fin n := σ ⟨st.sortedAsc, by omega⟩
        have hx : xMin ∈ st.unsorted := by
          rw [hInv.unsorted_eq]
          have hr : rank ℓ xMin = st.sortedAsc + 1 := by
            simpa [xMin] using rank_perm_apply hσ ⟨st.sortedAsc, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        exact Finset.ne_empty_of_mem hx
      rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G cmp νPlus νMinus .guarded hne]
      dsimp only
      cases hch : (chooseProcess G νPlus νMinus .guarded st).1 with
      | asc =>
        have hA := guarded_step_asc_app_le hℓ hcmp hσ hnu hhas hInv (by omega) hch x
          hDegInG rfl rfl hPrev.1
        have hsd : (runSubroutine G cmp νPlus νMinus .asc
            (chooseProcess G νPlus νMinus .guarded st).2 st).sortedDesc = st.sortedDesc := by
          let xMin : Fin n := σ ⟨st.sortedAsc, by omega⟩
          have hstepA := sortInv_step_asc hℓ hcmp hσ hhas (by omega) hInv
            (chooseProcess G νPlus νMinus .guarded st).2
          rw [runSubroutine_asc_spec G hℓ hcmp νPlus νMinus _ st xMin hstepA.1 hstepA.2.1]
        exact ⟨hA.1, by rw [hA.2, hsd]; exact hPrev.2⟩
      | desc =>
        have hD := guarded_step_desc_app_le hℓ hcmp hσ hnu hhas hInv (by omega) hch x
          hDegOutG rfl rfl hPrev.2
        have hsa : (runSubroutine G cmp νPlus νMinus .desc
            (chooseProcess G νPlus νMinus .guarded st).2 st).sortedAsc = st.sortedAsc := by
          let xMax : Fin n := σ ⟨n - 1 - st.sortedDesc, by omega⟩
          have hstepD := sortInv_step_desc hℓ hcmp hσ hhas (by omega) hInv
            (chooseProcess G νPlus νMinus .guarded st).2
          rw [runSubroutine_desc_spec G hℓ hcmp νPlus νMinus _ st xMax hstepD.1 hstepD.2.1]
        exact ⟨by rw [hD.1, hsa]; exact hPrev.1, hD.2⟩
  have hfin := hstep n le_rfl
  have hInvN := sortInv_of_steps hℓ hcmp hσ hhas .guarded n le_rfl
  rw [← candidateSortState_eq] at hfin hInvN
  rw [vertexAppearances_eq]
  have hsumN := hInvN.sum_sorted
  have hsplit :
      (if rank ℓ x ≤ (candidateSortState G cmp νPlus νMinus .guarded).sortedAsc then 1 else 0) +
      (if n - (candidateSortState G cmp νPlus νMinus .guarded).sortedDesc < rank ℓ x
        then 1 else 0) = 1 := by
    split_ifs <;> omega
  omega

/-- Repaired **Proposition 3.5** (`monotonicity-appearances`, `main.tex:377-383`, anchored at a
$\vec{\nu}$-ambiguous graph): for `νPlus + νMinus < n` and any graph `G` with `k` ambiguous simple
edges, under `StepPolicy.guarded` the total number of appearances satisfies
$n \le \mathrm{app}(G) \le n + 2k$. -/
theorem guardedCandidateSort_totalAppearances_bounds {n : ℕ} {G : Digraph (Fin n)}
    [DecidableRel G.Adj] {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ)
    {cmp : Fin n → Fin n → Bool} (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {νPlus νMinus k : ℕ} (hnu : νPlus + νMinus < n)
    (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k) :
    n ≤ totalAppearances (candidateSortState G cmp νPlus νMinus .guarded) ∧
    totalAppearances (candidateSortState G cmp νPlus νMinus .guarded) ≤ n + 2 * k := by
  classical
  rcases existsUnique_fin_groundTruth hℓ with ⟨σ, hσ, _⟩
  rcases (hasKAmbiguousSimpleEdges_iff _ _ _ _ _).1 hG with ⟨H, hH, hsw⟩
  have hlen := (candidateSort_correct hℓ hcmp hσ hG .guarded).2.2
  have hacc := candidateSort_verifications_add_rounds G cmp νPlus νMinus .guarded
  constructor
  · omega
  · rw [totalAppearances_eq]
    calc ∑ x : Fin n, vertexAppearances (candidateSortState G cmp νPlus νMinus .guarded) x
        ≤ ∑ x : Fin n,
            (1 + (simpleInDeg G x - simpleInDeg H x) + (simpleOutDeg G x - simpleOutDeg H x)) :=
          Finset.sum_le_sum fun x _ ↦
            guardedCandidateSort_vertexAppearances_le hℓ hcmp hnu hH hsw x
      _ = ∑ _x : Fin n, 1 +
            ∑ x : Fin n, (simpleInDeg G x - simpleInDeg H x) +
            ∑ x : Fin n, (simpleOutDeg G x - simpleOutDeg H x) := by
          simp only [Finset.sum_add_distrib]
      _ = n + 2 * k := by
          rw [hsw.sum_simpleInDeg_sub, hsw.sum_simpleOutDeg_sub]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega

/-- **Theorem 3.6** (`thm:general-result`, `main.tex:388-396`) for the repaired guarded
`CandidateSort` algorithm: if $\nu_+ + \nu_- < n$ and `G` has `k` ambiguous simple edges, then
`StepPolicy.guarded` sorts `G` correctly using at most $2k$ exact pairwise expert verifications,
and its log-heap-size sum satisfies
$\sum_{t=1}^n \log c_t \le n \log(1 + 2k / n) \le 2k$. -/
theorem guardedCandidateSort_verifications_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b))
    {νPlus νMinus k : ℕ} (hnu : νPlus + νMinus < n)
    (hG : HasKAmbiguousSimpleEdges G ℓ νPlus νMinus k) :
    (candidateSortState G cmp νPlus νMinus .guarded).verifications ≤ 2 * k ∧
    logHeapSum (candidateSortState G cmp νPlus νMinus .guarded) ≤
      (n : ℝ) * Real.log (1 + 2 * (k : ℝ) / n) ∧
    logHeapSum (candidateSortState G cmp νPlus νMinus .guarded) ≤ 2 * (k : ℝ) := by
  rcases existsUnique_fin_groundTruth hℓ with ⟨σ, hσ, _⟩
  have hlen := (candidateSort_correct hℓ hcmp hσ hG .guarded).2.2
  have hacc := candidateSort_verifications_add_rounds G cmp νPlus νMinus .guarded
  have htot := candidateSort_totalAppearances_eq_sum_roundSizes G cmp νPlus νMinus .guarded
  have hpos := (candidateSortSteps_accounting G cmp νPlus νMinus .guarded n).2.2
  rw [← candidateSortState_eq] at hpos
  have happ := guardedCandidateSort_totalAppearances_bounds hℓ hcmp hnu hG
  have hver : (candidateSortState G cmp νPlus νMinus .guarded).verifications ≤ 2 * k := by omega
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hne : (candidateSortState G cmp νPlus νMinus .guarded).roundSizes ≠ [] := by
    intro hemp
    rw [hemp, List.length_nil] at hlen
    omega
  have hlog1 : logHeapSum (candidateSortState G cmp νPlus νMinus .guarded) ≤
      (n : ℝ) * Real.log (1 + 2 * (k : ℝ) / n) := by
    rw [logHeapSum_eq]
    have hA3 := list_sum_log_le_mul_log_div _ hne hpos
    rw [hlen, ← htot] at hA3
    have hsum_le : ((totalAppearances (candidateSortState G cmp νPlus νMinus .guarded) : ℕ) : ℝ) /
        n ≤ 1 + 2 * (k : ℝ) / n := by
      have h1 : ((totalAppearances (candidateSortState G cmp νPlus νMinus .guarded) : ℕ) : ℝ) ≤
          (n : ℝ) + 2 * (k : ℝ) := by exact_mod_cast happ.2
      have h2 : ((n : ℝ) + 2 * (k : ℝ)) / n = 1 + 2 * (k : ℝ) / n := by
        field_simp [ne_of_gt hnPos]
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hnPos)
    have htotPos : 0 < ((totalAppearances (candidateSortState G cmp νPlus νMinus .guarded) : ℕ) :
        ℝ) / n := by
      have h1 : (0 : ℝ) < totalAppearances (candidateSortState G cmp νPlus νMinus .guarded) :=
        Nat.cast_pos.2 (by omega)
      exact div_pos h1 hnPos
    have hmono := Real.log_le_log htotPos hsum_le
    exact le_trans hA3 (mul_le_mul_of_nonneg_left hmono (le_of_lt hnPos))
  have hlog2 : (n : ℝ) * Real.log (1 + 2 * (k : ℝ) / n) ≤ 2 * (k : ℝ) := by
    have harg : 0 < 1 + 2 * (k : ℝ) / n := by positivity
    have hle := Real.log_le_sub_one_of_pos harg
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hnPos)
    have hrhs : (n : ℝ) * (1 + 2 * (k : ℝ) / n - 1) = 2 * (k : ℝ) := by
      field_simp [ne_of_gt hnPos]
      ring
    linarith
  exact ⟨hver, hlog1, le_trans hlog1 hlog2⟩

end GuardedBounds

end Papers.arxiv_2310_14113
