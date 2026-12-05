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

public import Papers.arxiv_2310_14113.Counterexamples

import Mathlib.Tactic.FinCases

/-!
# Finite Counterexamples to Literal Lemma 3.4 and Pairwise Proposition 3.5

Constructive `n = 6, ν = 2` kernel-verified disproofs on standard Lean axioms for:

1. **Lemma 3.4 (`deg=>verif`, `main.tex:366-373`)**: omitting $\nu_+, \nu_-$ from the degree
   formulas makes both the stated bound `2 k_2 + k_3` and the proof's `2 + k_2 + k_3` false on
   `n = 6, ν = 2` under BOTH `StepPolicy.literal` and `StepPolicy.guarded`.
2. **Proposition 3.5 (`monotonicity-appearances`, `main.tex:377-383`)**: for arbitrary intermediate
   graphs `G₁, G₂` separated by `1` switch, `app(G₁) ≤ app(G₂)` fails under BOTH policies, and
   `app(G₂) ≤ app(G₁) + 2` fails even under `StepPolicy.guarded`.

## Main results

* `Papers.arxiv_2310_14113.lemma_deg_to_verif_counterexample`: disproof of literal Lemma 3.4 for
  both policies.
* `Papers.arxiv_2310_14113.prop_monotonicity_nondecreasing_counterexample`: disproof of pairwise
  non-decreasingness `app(G₁) ≤ app(G₂)` for both policies.
* `Papers.arxiv_2310_14113.prop_monotonicity_guarded_step_counterexample`: disproof of pairwise
  `app(G₂) ≤ app(G₁) + 2` even for `StepPolicy.guarded`.
-/

public section

namespace Papers.arxiv_2310_14113

section Fin6TraceHelpers

private lemma fin6_asc_step {G : Digraph (Fin 6)} [DecidableRel G.Adj]
    {policy : StepPolicy} {t : ℕ} {U CA CD pool U' CA' CD' : Finset (Fin 6)} {sA sD : ℕ}
    {nextP : Process} {xMin : Fin 6}
    (hU : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).unsorted = U)
    (hCA : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).candAsc = CA)
    (hCD : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).candDesc = CD)
    (hsA : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).sortedAsc = sA)
    (hsD : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).sortedDesc = sD)
    (hne : U ≠ ∅)
    (hch : chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy t) =
      (.asc, nextP))
    (hpool : CA ∪ newAscCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy t) = pool)
    (hxmem : xMin ∈ pool) (hxmin : ∀ y ∈ pool, xMin ≤ y)
    (hU' : U.erase xMin = U') (hCA' : pool.erase xMin = CA') (hCD' : CD.erase xMin = CD') :
    let st := candidateSortSteps G (canonicalCmp 6) 2 2 policy t
    let st' := candidateSortSteps G (canonicalCmp 6) 2 2 policy (t + 1)
    st'.unsorted = U' ∧
    st'.candAsc = CA' ∧
    st'.candDesc = CD' ∧
    st'.sortedAsc = sA + 1 ∧
    st'.sortedDesc = sD ∧
    st'.proc = nextP ∧
    st'.roundSizes = pool.card :: st.roundSizes ∧
    (∀ y, st'.appAsc y = st.appAsc y + if y ∈ pool then 1 else 0) ∧
    (∀ y, st'.appDesc y = st.appDesc y) := by
  set st := candidateSortSteps G (canonicalCmp 6) 2 2 policy t
  have hne' : st.unsorted ≠ ∅ := by rw [hU]; exact hne
  have hpool' : st.candAsc ∪ newAscCandidates G 2 st = pool := by rw [hCA]; exact hpool
  have hEq : candidateSortSteps G (canonicalCmp 6) 2 2 policy (t + 1) =
      runSubroutine G (canonicalCmp 6) 2 2 .asc nextP st := by
    rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G _ 2 2 policy hne', hch]
  dsimp only
  rw [hEq, runSubroutine_asc_spec G (canonicalVal_injective 6) (canonicalCmp_spec 6) 2 2 nextP st
    xMin (by rw [hpool']; exact hxmem)
    (by intro y hy; rw [hpool'] at hy; exact (canonicalVal_strictMono 6).monotone (hxmin y hy))]
  simp only [hU, hCD, hsA, hsD, hpool', hU', hCA', hCD', implies_true, and_self]

private lemma fin6_desc_step {G : Digraph (Fin 6)} [DecidableRel G.Adj]
    {policy : StepPolicy} {t : ℕ} {U CA CD pool U' CA' CD' : Finset (Fin 6)} {sA sD : ℕ}
    {nextP : Process} {xMax : Fin 6}
    (hU : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).unsorted = U)
    (hCA : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).candAsc = CA)
    (hCD : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).candDesc = CD)
    (hsA : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).sortedAsc = sA)
    (hsD : (candidateSortSteps G (canonicalCmp 6) 2 2 policy t).sortedDesc = sD)
    (hne : U ≠ ∅)
    (hch : chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy t) =
      (.desc, nextP))
    (hpool : CD ∪ newDescCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy t) = pool)
    (hxmem : xMax ∈ pool) (hxmax : ∀ y ∈ pool, y ≤ xMax)
    (hU' : U.erase xMax = U') (hCA' : CA.erase xMax = CA') (hCD' : pool.erase xMax = CD') :
    let st := candidateSortSteps G (canonicalCmp 6) 2 2 policy t
    let st' := candidateSortSteps G (canonicalCmp 6) 2 2 policy (t + 1)
    st'.unsorted = U' ∧
    st'.candAsc = CA' ∧
    st'.candDesc = CD' ∧
    st'.sortedAsc = sA ∧
    st'.sortedDesc = sD + 1 ∧
    st'.proc = nextP ∧
    st'.roundSizes = pool.card :: st.roundSizes ∧
    (∀ y, st'.appAsc y = st.appAsc y) ∧
    (∀ y, st'.appDesc y = st.appDesc y + if y ∈ pool then 1 else 0) := by
  set st := candidateSortSteps G (canonicalCmp 6) 2 2 policy t
  have hne' : st.unsorted ≠ ∅ := by rw [hU]; exact hne
  have hpool' : st.candDesc ∪ newDescCandidates G 2 st = pool := by rw [hCD]; exact hpool
  have hEq : candidateSortSteps G (canonicalCmp 6) 2 2 policy (t + 1) =
      runSubroutine G (canonicalCmp 6) 2 2 .desc nextP st := by
    rw [candidateSortSteps_succ, candidateSortStep_of_nonempty G _ 2 2 policy hne', hch]
  dsimp only
  rw [hEq, runSubroutine_desc_spec G (canonicalVal_injective 6) (canonicalCmp_spec 6) 2 2 nextP st
    xMax (by rw [hpool']; exact hxmem)
    (by intro y hy; rw [hpool'] at hy; exact (canonicalVal_strictMono 6).monotone (hxmax y hy))]
  simp only [hU, hCA, hsA, hsD, hpool', hU', hCA', hCD', implies_true, and_self]

private lemma chooseProcess_both_pos {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (policy : StepPolicy) (st : SortState n)
    (hcur : (match st.proc with
      | .asc => st.candAsc.card + (newAscCandidates G νPlus st).card
      | .desc => st.candDesc.card + (newDescCandidates G νMinus st).card) ≠ 1)
    (hopp : (match st.proc with
      | .asc => st.candDesc.card + (newDescCandidates G νMinus st).card
      | .desc => st.candAsc.card + (newAscCandidates G νPlus st).card) ≠ 1)
    (hthA : 0 < ascThreshold n νPlus st.sortedAsc)
    (hthD : 0 < descThreshold n νMinus st.sortedDesc) :
    chooseProcess G νPlus νMinus policy st = (st.proc, st.proc.opp) := by
  cases policy with
  | literal => exact chooseProcess_literal_else G νPlus νMinus st hcur hopp
  | guarded =>
    rw [chooseProcess_guarded_else G νPlus νMinus st hcur hopp]
    have h1 : ¬(ascThreshold n νPlus st.sortedAsc > 0 ∧ descThreshold n νMinus st.sortedDesc = 0) :=
      by omega
    have h2 : ¬(descThreshold n νMinus st.sortedDesc > 0 ∧ ascThreshold n νPlus st.sortedAsc = 0) :=
      by omega
    simp [h1, h2]

private lemma fin6_choose_step0_both_pos {G : Digraph (Fin 6)} [DecidableRel G.Adj]
    (policy : StepPolicy) {SA SD : Finset (Fin 6)}
    (hSA : newAscCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0) = SA)
    (hSD : newDescCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0) = SD)
    (hcardA : SA.card ≠ 1) (hcardD : SD.card ≠ 1) :
    chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0) =
      (.asc, .desc) := by
  have h := chooseProcess_both_pos G 2 2 policy
    (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0)
  rw [hSA, hSD] at h
  simp only [candidateSortSteps_zero, initSortState_proc, initSortState_candAsc,
    initSortState_candDesc, initSortState_sortedAsc, initSortState_sortedDesc,
    ascThreshold_eq, descThreshold_eq] at h
  simpa [candidateSortSteps_zero] using
    h (by simpa using hcardA) (by simpa using hcardD) (by decide) (by decide)

private lemma fin6_switchList_degs (es : List (Fin 6 × Fin 6))
    (hv : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ 2)
    (hn : es.Nodup) (ha : ∀ p ∈ es, (p.2, p.1) ∉ es) :
    (∀ y : Fin 6,
      simpleInDeg (switchListGraph 6 2 es) y =
        (6 - 1 - y.val - 2) + (es.filter fun p ↦ p.2 == y).length) ∧
    (∀ y : Fin 6,
      simpleOutDeg (switchListGraph 6 2 es) y =
        (y.val - 2) + (es.filter fun p ↦ p.1 == y).length) :=
  ⟨switchListGraph_simpleInDeg 6 2 es hv hn ha, switchListGraph_simpleOutDeg 6 2 es hv hn ha⟩

end Fin6TraceHelpers

/-- **Disproof of literal Lemma 3.4 (`deg=>verif`, `main.tex:366-373`)** for BOTH
`StepPolicy.literal` and `StepPolicy.guarded`: on $n = 6, \nu_+ = \nu_- = 2$ with $k = 4$ switched
two-cycles, vertex $x = 2$ has rank $k_1 = 3$, $d_{\mathrm{in}}(x) = 3 = 6 - 3 + 0$ ($k_2 = 0$),
and $d_{\mathrm{out}}(x) = 2 = 3 - 1 + 0$ ($k_3 = 0$), yet $\mathrm{app}(x) \ge 3$, refuting both
the stated bound $2 k_2 + k_3 = 0$ and the proof's $2 + k_2 + k_3 = 2$. -/
theorem lemma_deg_to_verif_counterexample (policy : StepPolicy) :
    ∃ G : Digraph (Fin 6), ∃ _ : DecidableRel G.Adj, ∃ x : Fin 6,
      HasKAmbiguousSimpleEdges G (canonicalVal 6) 2 2 4 ∧
      rank (canonicalVal 6) x = 3 ∧
      simpleInDeg G x = 6 - rank (canonicalVal 6) x + 0 ∧
      simpleOutDeg G x = rank (canonicalVal 6) x - 1 + 0 ∧
      2 + 0 + 0 < vertexAppearances (candidateSortState G (canonicalCmp 6) 2 2 policy) x := by
  let es : List (Fin 6 × Fin 6) := [(3, 2), (4, 2), (2, 0), (2, 1)]
  have hvalid : ∀ p ∈ es, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ 2 := by decide
  have hnodup : es.Nodup := by decide
  have hasym : ∀ p ∈ es, (p.2, p.1) ∉ es := by decide
  let G := switchListGraph 6 2 es
  have hdegIn : ∀ y : Fin 6,
      simpleInDeg G y = (6 - 1 - y.val - 2) + (es.filter fun p ↦ p.2 == y).length :=
    switchListGraph_simpleInDeg 6 2 es hvalid hnodup hasym
  have hdegOut : ∀ y : Fin 6,
      simpleOutDeg G y = (y.val - 2) + (es.filter fun p ↦ p.1 == y).length :=
    switchListGraph_simpleOutDeg 6 2 es hvalid hnodup hasym
  refine ⟨G, inferInstance, 2,
    hasKAmbiguousSimpleEdges_switchListGraph 6 2 es hvalid hnodup hasym,
    by simp [rank_canonicalVal],
    by rw [rank_canonicalVal, hdegIn]; decide,
    by rw [rank_canonicalVal, hdegOut]; decide, ?_⟩
  -- Step 0 -> 1: A runs on {0, 1, 2}, pops 0, C_A = {1, 2}, appAsc 2 = 1
  have hSA0 : newAscCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0) =
      {0, 1, 2} := by
    ext y; rw [mem_newAscCandidates, ascThreshold_eq, hdegIn y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candAsc,
      initSortState_sortedAsc]
    fin_cases y <;> decide
  have hSD0 : newDescCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, descThreshold_eq, hdegOut y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candDesc,
      initSortState_sortedDesc]
    fin_cases y <;> decide
  have hch0 : chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0) =
      (.asc, .desc) :=
    fin6_choose_step0_both_pos policy hSA0 hSD0 (by decide) (by decide)
  have hs1 := fin6_asc_step (G := G) (policy := policy) (t := 0)
    (U := {0, 1, 2, 3, 4, 5}) (CA := ∅) (CD := ∅) (pool := {0, 1, 2})
    (U' := {1, 2, 3, 4, 5}) (CA' := {1, 2}) (CD' := ∅) (sA := 0) (sD := 0)
    (nextP := .desc) (xMin := 0) (by rw [candidateSortSteps_zero, initSortState_unsorted]; decide)
    (by simp) (by simp) (by simp) (by simp)
    (by decide) hch0 (by rw [hSA0]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  -- Step 1 -> 2: D runs on {4, 5}, pops 5, C_D = {4}
  have hSA1 : newAscCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 1) = ∅ := by
    ext y; rw [mem_newAscCandidates, hs1.1, hs1.2.1, hs1.2.2.2.1, ascThreshold_eq, hdegIn y]
    fin_cases y <;> decide
  have hSD1 : newDescCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 1) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, hs1.1, hs1.2.2.1, hs1.2.2.2.2.1, descThreshold_eq, hdegOut y]
    fin_cases y <;> decide
  have hch1 : chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy 1) =
      (.desc, .asc) := by
    have h := chooseProcess_both_pos G 2 2 policy
      (candidateSortSteps G (canonicalCmp 6) 2 2 policy 1)
    rw [hs1.2.2.2.2.2.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hSA1, hSD1,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have hs2 := fin6_desc_step (G := G) (policy := policy) (t := 1)
    (pool := {4, 5}) (U' := {1, 2, 3, 4}) (CA' := {1, 2}) (CD' := {4}) (nextP := .asc) (xMax := 5)
    hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1 hs1.2.2.2.2.1 (by decide) hch1
    (by rw [hSD1]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  -- Step 2 -> 3: A runs on {1, 2}, pops 1, C_A = {2}, appAsc 2 = 2
  have hSA2 : newAscCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 2) = ∅ := by
    ext y; rw [mem_newAscCandidates, hs2.1, hs2.2.1, hs2.2.2.2.1, ascThreshold_eq, hdegIn y]
    fin_cases y <;> decide
  have hSD2 : newDescCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 2) =
      {2, 3} := by
    ext y; rw [mem_newDescCandidates, hs2.1, hs2.2.2.1, hs2.2.2.2.2.1, descThreshold_eq, hdegOut y]
    fin_cases y <;> decide
  have hch2 : chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy 2) =
      (.asc, .desc) := by
    have h := chooseProcess_both_pos G 2 2 policy
      (candidateSortSteps G (canonicalCmp 6) 2 2 policy 2)
    rw [hs2.2.2.2.2.2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2.1, hSA2, hSD2,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have hs3 := fin6_asc_step (G := G) (policy := policy) (t := 2)
    (pool := {1, 2}) (U' := {2, 3, 4}) (CA' := {2}) (CD' := {4}) (nextP := .desc) (xMin := 1)
    hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.1 (by decide) hch2
    (by rw [hSA2]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  -- Step 3 -> 4: A has singleton pool {2}, runs (.asc, .asc), appAsc 2 = 3
  have hSA3 : newAscCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 3) = ∅ := by
    ext y; rw [mem_newAscCandidates, hs3.1, hs3.2.1, hs3.2.2.2.1, ascThreshold_eq, hdegIn y]
    fin_cases y <;> decide
  have hSD3 : newDescCandidates G 2 (candidateSortSteps G (canonicalCmp 6) 2 2 policy 3) =
      {2, 3} := by
    ext y; rw [mem_newDescCandidates, hs3.1, hs3.2.2.1, hs3.2.2.2.2.1, descThreshold_eq, hdegOut y]
    fin_cases y <;> decide
  have hch3 : chooseProcess G 2 2 policy (candidateSortSteps G (canonicalCmp 6) 2 2 policy 3) =
      (.asc, .asc) := by
    have h := chooseProcess_eq_of_opp_one G 2 2 policy
      (candidateSortSteps G (canonicalCmp 6) 2 2 policy 3)
    rw [hs3.2.2.2.2.2.1, hs3.2.1, hs3.2.2.1, hSA3, hSD3] at h
    dsimp only at h
    exact h (by decide) (by decide)
  have hs4 := fin6_asc_step (G := G) (policy := policy) (t := 3)
    (pool := {2}) (U' := {3, 4}) (CA' := ∅) (CD' := {4}) (nextP := .asc) (xMin := 2)
    hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1 hs3.2.2.2.2.1 (by decide) hch3
    (by rw [hSA3]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have happ4 : (candidateSortSteps G (canonicalCmp 6) 2 2 policy 4).appAsc 2 = 3 := by
    have h4 : (candidateSortSteps G (canonicalCmp 6) 2 2 policy 4).appAsc 2 =
        (candidateSortSteps G (canonicalCmp 6) 2 2 policy 3).appAsc 2 +
          if (2 : Fin 6) ∈ ({2} : Finset (Fin 6)) then 1 else 0 := hs4.2.2.2.2.2.2.2.1 2
    have h3 : (candidateSortSteps G (canonicalCmp 6) 2 2 policy 3).appAsc 2 =
        (candidateSortSteps G (canonicalCmp 6) 2 2 policy 2).appAsc 2 +
          if (2 : Fin 6) ∈ ({1, 2} : Finset (Fin 6)) then 1 else 0 := hs3.2.2.2.2.2.2.2.1 2
    have h2 : (candidateSortSteps G (canonicalCmp 6) 2 2 policy 2).appAsc 2 =
        (candidateSortSteps G (canonicalCmp 6) 2 2 policy 1).appAsc 2 := hs2.2.2.2.2.2.2.2.1 2
    have h1 : (candidateSortSteps G (canonicalCmp 6) 2 2 policy 1).appAsc 2 =
        (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0).appAsc 2 +
          if (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) then 1 else 0 := hs1.2.2.2.2.2.2.2.1 2
    have h0 : (candidateSortSteps G (canonicalCmp 6) 2 2 policy 0).appAsc 2 = 0 := by simp
    have hm1 : (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) := by decide
    have hm3 : (2 : Fin 6) ∈ ({1, 2} : Finset (Fin 6)) := by decide
    have hm4 : (2 : Fin 6) ∈ ({2} : Finset (Fin 6)) := by decide
    rw [h4, h3, h2, h1, h0]
    simp only [hm1, hm3, hm4, ↓reduceIte]
  have hmono := (candidateSortSteps_mono G (canonicalCmp 6) 2 2 policy
    (t₁ := 4) (t₂ := 6) (by omega)).2.2.2.1 2
  rw [← candidateSortState_eq] at hmono
  rw [vertexAppearances_eq]
  omega

private lemma trace_nondec_G1 (policy : StepPolicy) :
    totalAppearances (candidateSortState
      (switchListGraph 6 2 [(5, 4), (1, 0), (4, 3)]) (canonicalCmp 6) 2 2 policy) = 9 := by
  let es₁ : List (Fin 6 × Fin 6) := [(5, 4), (1, 0), (4, 3)]
  let G₁ := switchListGraph 6 2 es₁
  have ⟨hdegIn₁, hdegOut₁⟩ := fin6_switchList_degs es₁ (by decide) (by decide) (by decide)
  have h1_0 : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 0) =
      {0} := by
    ext y; rw [mem_newAscCandidates, ascThreshold_eq, hdegIn₁ y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candAsc,
      initSortState_sortedAsc]
    fin_cases y <;> decide
  have hc1_0 : chooseProcess G₁ 2 2 policy (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 0) =
      (.asc, .asc) := by
    have h := chooseProcess_eq_of_cur_one G₁ 2 2 policy
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 0)
    rw [h1_0] at h
    simp only [candidateSortSteps_zero, initSortState_proc, initSortState_candAsc] at h
    simpa [candidateSortSteps_zero] using h (by decide)
  have s1_1 := fin6_asc_step (G := G₁) (policy := policy) (t := 0) (U := {0, 1, 2, 3, 4, 5})
    (CA := ∅) (CD := ∅) (pool := {0}) (U' := {1, 2, 3, 4, 5}) (CA' := ∅) (CD' := ∅)
    (sA := 0) (sD := 0) (nextP := .asc) (xMin := 0)
    (by rw [candidateSortSteps_zero, initSortState_unsorted]; decide)
    (by simp) (by simp) (by simp) (by simp) (by decide) hc1_0
    (by rw [h1_0]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_1 : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 1) =
      {1} := by
    ext y; rw [mem_newAscCandidates, s1_1.1, s1_1.2.1, s1_1.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have hc1_1 : chooseProcess G₁ 2 2 policy (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 1) =
      (.asc, .asc) := by
    have h := chooseProcess_eq_of_cur_one G₁ 2 2 policy
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 1)
    rw [s1_1.2.2.2.2.2.1, s1_1.2.1, h1_1] at h
    dsimp only at h
    exact h (by decide)
  have s1_2 := fin6_asc_step (G := G₁) (policy := policy) (t := 1) (pool := {1})
    (U' := {2, 3, 4, 5}) (CA' := ∅) (CD' := ∅) (nextP := .asc) (xMin := 1)
    s1_1.1 s1_1.2.1 s1_1.2.2.1 s1_1.2.2.2.1 s1_1.2.2.2.2.1 (by decide) hc1_1
    (by rw [h1_1]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_2A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 2) =
      {2, 3, 4} := by
    ext y; rw [mem_newAscCandidates, s1_2.1, s1_2.2.1, s1_2.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have h1_2D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 2) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, s1_2.1, s1_2.2.2.1, s1_2.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_2 : chooseProcess G₁ 2 2 policy (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 2) =
      (.asc, .desc) := by
    have h := chooseProcess_both_pos G₁ 2 2 policy
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 2)
    rw [s1_2.2.2.2.2.2.1, s1_2.2.1, s1_2.2.2.1, s1_2.2.2.2.1, s1_2.2.2.2.2.1, h1_2A, h1_2D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s1_3 := fin6_asc_step (G := G₁) (policy := policy) (t := 2) (pool := {2, 3, 4})
    (U' := {3, 4, 5}) (CA' := {3, 4}) (CD' := ∅) (nextP := .desc) (xMin := 2)
    s1_2.1 s1_2.2.1 s1_2.2.2.1 s1_2.2.2.2.1 s1_2.2.2.2.2.1
    (by decide) hc1_2 (by rw [h1_2A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_3A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 3) =
      {5} := by
    ext y; rw [mem_newAscCandidates, s1_3.1, s1_3.2.1, s1_3.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have h1_3D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 3) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, s1_3.1, s1_3.2.2.1, s1_3.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  let nextP1_3 : Process := match policy with | .literal => .asc | .guarded => .desc
  have hc1_3 : chooseProcess G₁ 2 2 policy (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 3) =
      (.desc, nextP1_3) := by
    cases policy with
    | literal =>
      have h := chooseProcess_literal_else G₁ 2 2
        (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .literal 3)
      rw [s1_3.2.2.2.2.2.1, s1_3.2.1, s1_3.2.2.1, h1_3A, h1_3D] at h
      dsimp only at h
      exact h (by decide) (by decide)
    | guarded =>
      have h := chooseProcess_guarded_else G₁ 2 2
        (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 3)
      rw [s1_3.2.2.2.2.2.1, s1_3.2.1, s1_3.2.2.1, s1_3.2.2.2.1, s1_3.2.2.2.2.1, h1_3A, h1_3D,
        ascThreshold_eq, descThreshold_eq] at h
      dsimp only at h
      have h' := h (by decide) (by decide)
      simpa [nextP1_3] using h'
  have s1_4 := fin6_desc_step (G := G₁) (policy := policy) (t := 3) (pool := {4, 5})
    (U' := {3, 4}) (CA' := {3, 4}) (CD' := {4}) (nextP := nextP1_3) (xMax := 5)
    s1_3.1 s1_3.2.1 s1_3.2.2.1 s1_3.2.2.2.1 s1_3.2.2.2.2.1
    (by decide) hc1_3 (by rw [h1_3D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_4A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 4) = ∅ := by
    ext y; rw [mem_newAscCandidates, s1_4.1, s1_4.2.1, s1_4.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have h1_4D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 4) =
      ∅ := by
    ext y; rw [mem_newDescCandidates, s1_4.1, s1_4.2.2.1, s1_4.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_4 : chooseProcess G₁ 2 2 policy (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 4) =
      (.desc, .desc) := by
    cases policy with
    | literal =>
      have h := chooseProcess_eq_of_opp_one G₁ 2 2 .literal
        (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .literal 4)
      rw [s1_4.2.2.2.2.2.1, s1_4.2.1, s1_4.2.2.1, h1_4A, h1_4D] at h
      dsimp only [nextP1_3] at h
      exact h (by decide) (by decide)
    | guarded =>
      have h := chooseProcess_eq_of_cur_one G₁ 2 2 .guarded
        (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 4)
      rw [s1_4.2.2.2.2.2.1, s1_4.2.2.1, h1_4D] at h
      dsimp only [nextP1_3] at h
      exact h (by decide)
  have s1_5 := fin6_desc_step (G := G₁) (policy := policy) (t := 4) (pool := {4})
    (U' := {3}) (CA' := {3}) (CD' := ∅) (nextP := .desc) (xMax := 4)
    s1_4.1 s1_4.2.1 s1_4.2.2.1 s1_4.2.2.2.1 s1_4.2.2.2.2.1 (by decide) hc1_4
    (by rw [h1_4D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_5D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 5) =
      {3} := by
    ext y; rw [mem_newDescCandidates, s1_5.1, s1_5.2.2.1, s1_5.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_5 : chooseProcess G₁ 2 2 policy (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 5) =
      (.desc, .desc) := by
    have h := chooseProcess_eq_of_cur_one G₁ 2 2 policy
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 policy 5)
    rw [s1_5.2.2.2.2.2.1, s1_5.2.2.1, h1_5D] at h
    dsimp only at h
    exact h (by decide)
  have s1_6 := fin6_desc_step (G := G₁) (policy := policy) (t := 5) (pool := {3})
    (U' := ∅) (CA' := ∅) (CD' := ∅) (nextP := .desc) (xMax := 3)
    s1_5.1 s1_5.2.1 s1_5.2.2.1 s1_5.2.2.2.1 s1_5.2.2.2.2.1 (by decide) hc1_5
    (by rw [h1_5D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  rw [candidateSort_totalAppearances_eq_sum_roundSizes, candidateSortState_eq,
    s1_6.2.2.2.2.2.2.1, s1_5.2.2.2.2.2.2.1, s1_4.2.2.2.2.2.2.1, s1_3.2.2.2.2.2.2.1,
    s1_2.2.2.2.2.2.2.1, s1_1.2.2.2.2.2.2.1]
  simp [candidateSortSteps_zero, initSortState_roundSizes]

private lemma trace_nondec_G2 (policy : StepPolicy) :
    totalAppearances (candidateSortState
      (switchListGraph 6 2 ([(5, 4), (1, 0), (4, 3)] ++ [(0, 2)]))
      (canonicalCmp 6) 2 2 policy) = 8 := by
  let es₂ : List (Fin 6 × Fin 6) := [(5, 4), (1, 0), (4, 3)] ++ [(0, 2)]
  let G₂ := switchListGraph 6 2 es₂
  have ⟨hdegIn₂, hdegOut₂⟩ := fin6_switchList_degs es₂ (by decide) (by decide) (by decide)
  have h2_0 : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 0) =
      {0} := by
    ext y; rw [mem_newAscCandidates, ascThreshold_eq, hdegIn₂ y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candAsc,
      initSortState_sortedAsc]
    fin_cases y <;> decide
  have hc2_0 : chooseProcess G₂ 2 2 policy (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 0) =
      (.asc, .asc) := by
    have h := chooseProcess_eq_of_cur_one G₂ 2 2 policy
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 0)
    rw [h2_0] at h
    simp only [candidateSortSteps_zero, initSortState_proc, initSortState_candAsc] at h
    simpa [candidateSortSteps_zero] using h (by decide)
  have s2_1 := fin6_asc_step (G := G₂) (policy := policy) (t := 0) (U := {0, 1, 2, 3, 4, 5})
    (CA := ∅) (CD := ∅) (pool := {0}) (U' := {1, 2, 3, 4, 5}) (CA' := ∅) (CD' := ∅)
    (sA := 0) (sD := 0) (nextP := .asc) (xMin := 0)
    (by rw [candidateSortSteps_zero, initSortState_unsorted]; decide)
    (by simp) (by simp) (by simp) (by simp) (by decide) hc2_0
    (by rw [h2_0]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_1A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 1) =
      {1, 2} := by
    ext y; rw [mem_newAscCandidates, s2_1.1, s2_1.2.1, s2_1.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_1D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 1) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, s2_1.1, s2_1.2.2.1, s2_1.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_1 : chooseProcess G₂ 2 2 policy (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 1) =
      (.asc, .desc) := by
    have h := chooseProcess_both_pos G₂ 2 2 policy
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 1)
    rw [s2_1.2.2.2.2.2.1, s2_1.2.1, s2_1.2.2.1, s2_1.2.2.2.1, s2_1.2.2.2.2.1, h2_1A, h2_1D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s2_2 := fin6_asc_step (G := G₂) (policy := policy) (t := 1) (pool := {1, 2})
    (U' := {2, 3, 4, 5}) (CA' := {2}) (CD' := ∅) (nextP := .desc) (xMin := 1)
    s2_1.1 s2_1.2.1 s2_1.2.2.1 s2_1.2.2.2.1 s2_1.2.2.2.2.1
    (by decide) hc2_1 (by rw [h2_1A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_2A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 2) =
      {3, 4} := by
    ext y; rw [mem_newAscCandidates, s2_2.1, s2_2.2.1, s2_2.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_2D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 2) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, s2_2.1, s2_2.2.2.1, s2_2.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_2 : chooseProcess G₂ 2 2 policy (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 2) =
      (.desc, .asc) := by
    have h := chooseProcess_both_pos G₂ 2 2 policy
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 2)
    rw [s2_2.2.2.2.2.2.1, s2_2.2.1, s2_2.2.2.1, s2_2.2.2.2.1, s2_2.2.2.2.2.1, h2_2A, h2_2D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s2_3 := fin6_desc_step (G := G₂) (policy := policy) (t := 2) (pool := {4, 5})
    (U' := {2, 3, 4}) (CA' := {2}) (CD' := {4}) (nextP := .asc) (xMax := 5)
    s2_2.1 s2_2.2.1 s2_2.2.2.1 s2_2.2.2.2.1 s2_2.2.2.2.2.1
    (by decide) hc2_2 (by rw [h2_2D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_3A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 3) =
      {3, 4} := by
    ext y; rw [mem_newAscCandidates, s2_3.1, s2_3.2.1, s2_3.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_3D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 3) =
      ∅ := by
    ext y; rw [mem_newDescCandidates, s2_3.1, s2_3.2.2.1, s2_3.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_3 : chooseProcess G₂ 2 2 policy (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 3) =
      (.desc, .desc) := by
    have h := chooseProcess_eq_of_opp_one G₂ 2 2 policy
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 3)
    rw [s2_3.2.2.2.2.2.1, s2_3.2.1, s2_3.2.2.1, h2_3A, h2_3D] at h
    dsimp only at h
    exact h (by decide) (by decide)
  have s2_4 := fin6_desc_step (G := G₂) (policy := policy) (t := 3) (pool := {4})
    (U' := {2, 3}) (CA' := {2}) (CD' := ∅) (nextP := .desc) (xMax := 4)
    s2_3.1 s2_3.2.1 s2_3.2.2.1 s2_3.2.2.2.1 s2_3.2.2.2.2.1 (by decide) hc2_3
    (by rw [h2_3D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_4D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 4) =
      {3} := by
    ext y; rw [mem_newDescCandidates, s2_4.1, s2_4.2.2.1, s2_4.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_4 : chooseProcess G₂ 2 2 policy (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 4) =
      (.desc, .desc) := by
    have h := chooseProcess_eq_of_cur_one G₂ 2 2 policy
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 4)
    rw [s2_4.2.2.2.2.2.1, s2_4.2.2.1, h2_4D] at h
    dsimp only at h
    exact h (by decide)
  have s2_5 := fin6_desc_step (G := G₂) (policy := policy) (t := 4) (pool := {3})
    (U' := {2}) (CA' := {2}) (CD' := ∅) (nextP := .desc) (xMax := 3)
    s2_4.1 s2_4.2.1 s2_4.2.2.1 s2_4.2.2.2.1 s2_4.2.2.2.2.1 (by decide) hc2_4
    (by rw [h2_4D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_5D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 5) =
      {2} := by
    ext y; rw [mem_newDescCandidates, s2_5.1, s2_5.2.2.1, s2_5.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_5 : chooseProcess G₂ 2 2 policy (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 5) =
      (.desc, .desc) := by
    have h := chooseProcess_eq_of_cur_one G₂ 2 2 policy
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 policy 5)
    rw [s2_5.2.2.2.2.2.1, s2_5.2.2.1, h2_5D] at h
    dsimp only at h
    exact h (by decide)
  have s2_6 := fin6_desc_step (G := G₂) (policy := policy) (t := 5) (pool := {2})
    (U' := ∅) (CA' := ∅) (CD' := ∅) (nextP := .desc) (xMax := 2)
    s2_5.1 s2_5.2.1 s2_5.2.2.1 s2_5.2.2.2.1 s2_5.2.2.2.2.1 (by decide) hc2_5
    (by rw [h2_5D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  rw [candidateSort_totalAppearances_eq_sum_roundSizes, candidateSortState_eq,
    s2_6.2.2.2.2.2.2.1, s2_5.2.2.2.2.2.2.1, s2_4.2.2.2.2.2.2.1, s2_3.2.2.2.2.2.2.1,
    s2_2.2.2.2.2.2.2.1, s2_1.2.2.2.2.2.2.1]
  simp [candidateSortSteps_zero, initSortState_roundSizes]

/-- **Disproof of Proposition 3.5 non-decreasingness (`monotonicity-appearances`,
`main.tex:377-383`)** for BOTH `StepPolicy.literal` and `StepPolicy.guarded`: there exist graphs
`G₁, G₂` on `Fin 6` with $\nu_+ = \nu_- = 2$ such that `G₂` is obtained from `G₁` by switching a
single two-cycle, yet $\mathrm{app}(G_2) = 8 < 9 = \mathrm{app}(G_1)$. -/
theorem prop_monotonicity_nondecreasing_counterexample (policy : StepPolicy) :
    ∃ G₁ G₂ : Digraph (Fin 6), ∃ (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      HasKAmbiguousSimpleEdges G₁ (canonicalVal 6) 2 2 3 ∧
      HasKAmbiguousSimpleEdges G₂ (canonicalVal 6) 2 2 4 ∧
      ObtainedBySwitching G₁ G₂ 1 ∧
      totalAppearances (candidateSortState G₂ (canonicalCmp 6) 2 2 policy) <
        totalAppearances (candidateSortState G₁ (canonicalCmp 6) 2 2 policy) := by
  let es₁ : List (Fin 6 × Fin 6) := [(5, 4), (1, 0), (4, 3)]
  let es₂ : List (Fin 6 × Fin 6) := es₁ ++ [(0, 2)]
  have hv₁ : ∀ p ∈ es₁, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ 2 := by decide
  have hn₁ : es₁.Nodup := by decide
  have ha₁ : ∀ p ∈ es₁, (p.2, p.1) ∉ es₁ := by decide
  have hv₂ : ∀ p ∈ es₂, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ 2 := by decide
  have hn₂ : es₂.Nodup := by decide
  have ha₂ : ∀ p ∈ es₂, (p.2, p.1) ∉ es₂ := by decide
  refine ⟨switchListGraph 6 2 es₁, switchListGraph 6 2 es₂, inferInstance, inferInstance,
    hasKAmbiguousSimpleEdges_switchListGraph 6 2 es₁ hv₁ hn₁ ha₁,
    hasKAmbiguousSimpleEdges_switchListGraph 6 2 es₂ hv₂ hn₂ ha₂,
    obtainedBySwitching_switchListGraph_append_one 6 2 es₁ 0 2 hv₁ ha₁ (by decide)
      (by decide) (by decide), ?_⟩
  rw [trace_nondec_G1 policy, trace_nondec_G2 policy]
  omega

private lemma trace_guarded_G1 :
    totalAppearances (candidateSortState
      (switchListGraph 6 2 [(5, 3), (0, 1), (4, 3), (4, 2)])
      (canonicalCmp 6) 2 2 .guarded) = 9 := by
  let es₁ : List (Fin 6 × Fin 6) := [(5, 3), (0, 1), (4, 3), (4, 2)]
  let G₁ := switchListGraph 6 2 es₁
  have ⟨hdegIn₁, hdegOut₁⟩ := fin6_switchList_degs es₁ (by decide) (by decide) (by decide)
  have h1_0A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 0) =
      {0, 1} := by
    ext y; rw [mem_newAscCandidates, ascThreshold_eq, hdegIn₁ y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candAsc,
      initSortState_sortedAsc]
    fin_cases y <;> decide
  have h1_0D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 0) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, descThreshold_eq, hdegOut₁ y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candDesc,
      initSortState_sortedDesc]
    fin_cases y <;> decide
  have hc1_0 : chooseProcess G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 0) = (.asc, .desc) :=
    fin6_choose_step0_both_pos .guarded h1_0A h1_0D (by decide) (by decide)
  have s1_1 := fin6_asc_step (G := G₁) (policy := .guarded) (t := 0) (U := {0, 1, 2, 3, 4, 5})
    (CA := ∅) (CD := ∅) (pool := {0, 1}) (U' := {1, 2, 3, 4, 5}) (CA' := {1}) (CD' := ∅)
    (sA := 0) (sD := 0) (nextP := .desc) (xMin := 0)
    (by rw [candidateSortSteps_zero, initSortState_unsorted]; decide)
    (by simp) (by simp) (by simp) (by simp) (by decide) hc1_0
    (by rw [h1_0A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_1A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 1) =
      {2, 3} := by
    ext y; rw [mem_newAscCandidates, s1_1.1, s1_1.2.1, s1_1.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have h1_1D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 1) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, s1_1.1, s1_1.2.2.1, s1_1.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_1 : chooseProcess G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 1) = (.desc, .asc) := by
    have h := chooseProcess_both_pos G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 1)
    rw [s1_1.2.2.2.2.2.1, s1_1.2.1, s1_1.2.2.1, s1_1.2.2.2.1, s1_1.2.2.2.2.1, h1_1A, h1_1D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s1_2 := fin6_desc_step (G := G₁) (policy := .guarded) (t := 1) (pool := {4, 5})
    (U' := {1, 2, 3, 4}) (CA' := {1}) (CD' := {4}) (nextP := .asc) (xMax := 5)
    s1_1.1 s1_1.2.1 s1_1.2.2.1 s1_1.2.2.2.1 s1_1.2.2.2.2.1
    (by decide) hc1_1 (by rw [h1_1D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_2A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 2) =
      {2, 3} := by
    ext y; rw [mem_newAscCandidates, s1_2.1, s1_2.2.1, s1_2.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have h1_2D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 2) =
      ∅ := by
    ext y; rw [mem_newDescCandidates, s1_2.1, s1_2.2.2.1, s1_2.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_2 : chooseProcess G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 2) = (.desc, .desc) := by
    have h := chooseProcess_eq_of_opp_one G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 2)
    rw [s1_2.2.2.2.2.2.1, s1_2.2.1, s1_2.2.2.1, h1_2A, h1_2D] at h
    dsimp only at h
    exact h (by decide) (by decide)
  have s1_3 := fin6_desc_step (G := G₁) (policy := .guarded) (t := 2) (pool := {4})
    (U' := {1, 2, 3}) (CA' := {1}) (CD' := ∅) (nextP := .desc) (xMax := 4)
    s1_2.1 s1_2.2.1 s1_2.2.2.1 s1_2.2.2.2.1 s1_2.2.2.2.2.1
    (by decide) hc1_2 (by rw [h1_2D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_3D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 3) =
      {3} := by
    ext y; rw [mem_newDescCandidates, s1_3.1, s1_3.2.2.1, s1_3.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_3 : chooseProcess G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 3) = (.desc, .desc) := by
    have h := chooseProcess_eq_of_cur_one G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 3)
    rw [s1_3.2.2.2.2.2.1, s1_3.2.2.1, h1_3D] at h
    dsimp only at h
    exact h (by decide)
  have s1_4 := fin6_desc_step (G := G₁) (policy := .guarded) (t := 3) (pool := {3})
    (U' := {1, 2}) (CA' := {1}) (CD' := ∅) (nextP := .desc) (xMax := 3)
    s1_3.1 s1_3.2.1 s1_3.2.2.1 s1_3.2.2.2.1 s1_3.2.2.2.2.1
    (by decide) hc1_3 (by rw [h1_3D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_4A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 4) =
      {2} := by
    ext y; rw [mem_newAscCandidates, s1_4.1, s1_4.2.1, s1_4.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have h1_4D : newDescCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 4) =
      {1, 2} := by
    ext y; rw [mem_newDescCandidates, s1_4.1, s1_4.2.2.1, s1_4.2.2.2.2.1, descThreshold_eq,
      hdegOut₁ y]
    fin_cases y <;> decide
  have hc1_4 : chooseProcess G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 4) = (.asc, .asc) := by
    have h := chooseProcess_guarded_else G₁ 2 2
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 4)
    rw [s1_4.2.2.2.2.2.1, s1_4.2.1, s1_4.2.2.1, s1_4.2.2.2.1, s1_4.2.2.2.2.1, h1_4A, h1_4D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    have h' := h (by decide) (by decide)
    simpa using h'
  have s1_5 := fin6_asc_step (G := G₁) (policy := .guarded) (t := 4) (pool := {1, 2})
    (U' := {2}) (CA' := {2}) (CD' := ∅) (nextP := .asc) (xMin := 1)
    s1_4.1 s1_4.2.1 s1_4.2.2.1 s1_4.2.2.2.1 s1_4.2.2.2.2.1
    (by decide) hc1_4 (by rw [h1_4A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h1_5A : newAscCandidates G₁ 2 (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 5) =
      ∅ := by
    ext y; rw [mem_newAscCandidates, s1_5.1, s1_5.2.1, s1_5.2.2.2.1, ascThreshold_eq, hdegIn₁ y]
    fin_cases y <;> decide
  have hc1_5 : chooseProcess G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 5) = (.asc, .asc) := by
    have h := chooseProcess_eq_of_cur_one G₁ 2 2 .guarded
      (candidateSortSteps G₁ (canonicalCmp 6) 2 2 .guarded 5)
    rw [s1_5.2.2.2.2.2.1, s1_5.2.1, h1_5A] at h
    dsimp only at h
    exact h (by decide)
  have s1_6 := fin6_asc_step (G := G₁) (policy := .guarded) (t := 5) (pool := {2})
    (U' := ∅) (CA' := ∅) (CD' := ∅) (nextP := .asc) (xMin := 2)
    s1_5.1 s1_5.2.1 s1_5.2.2.1 s1_5.2.2.2.1 s1_5.2.2.2.2.1
    (by decide) hc1_5 (by rw [h1_5A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  rw [candidateSort_totalAppearances_eq_sum_roundSizes, candidateSortState_eq,
    s1_6.2.2.2.2.2.2.1, s1_5.2.2.2.2.2.2.1, s1_4.2.2.2.2.2.2.1, s1_3.2.2.2.2.2.2.1,
    s1_2.2.2.2.2.2.2.1, s1_1.2.2.2.2.2.2.1]
  simp [candidateSortSteps_zero, initSortState_roundSizes]

private lemma trace_guarded_G2_step3 :
    let G₂ := switchListGraph 6 2 ([(5, 3), (0, 1), (4, 3), (4, 2)] ++ [(3, 2)])
    let st3 := candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 3
    st3.unsorted = {2, 3, 4} ∧ st3.candAsc = {2, 3} ∧ st3.candDesc = {4} ∧
    st3.sortedAsc = 2 ∧ st3.sortedDesc = 1 ∧ st3.proc = .desc ∧
    st3.roundSizes = [3, 2, 3] := by
  let es₂ : List (Fin 6 × Fin 6) := [(5, 3), (0, 1), (4, 3), (4, 2)] ++ [(3, 2)]
  let G₂ := switchListGraph 6 2 es₂
  have ⟨hdegIn₂, hdegOut₂⟩ := fin6_switchList_degs es₂ (by decide) (by decide) (by decide)
  have h2_0A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 0) =
      {0, 1, 2} := by
    ext y; rw [mem_newAscCandidates, ascThreshold_eq, hdegIn₂ y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candAsc,
      initSortState_sortedAsc]
    fin_cases y <;> decide
  have h2_0D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 0) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, descThreshold_eq, hdegOut₂ y]
    simp only [candidateSortSteps_zero, initSortState_unsorted, initSortState_candDesc,
      initSortState_sortedDesc]
    fin_cases y <;> decide
  have hc2_0 : chooseProcess G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 0) = (.asc, .desc) :=
    fin6_choose_step0_both_pos .guarded h2_0A h2_0D (by decide) (by decide)
  have s2_1 := fin6_asc_step (G := G₂) (policy := .guarded) (t := 0) (U := {0, 1, 2, 3, 4, 5})
    (CA := ∅) (CD := ∅) (pool := {0, 1, 2}) (U' := {1, 2, 3, 4, 5}) (CA' := {1, 2}) (CD' := ∅)
    (sA := 0) (sD := 0) (nextP := .desc) (xMin := 0)
    (by rw [candidateSortSteps_zero, initSortState_unsorted]; decide)
    (by simp) (by simp) (by simp) (by simp) (by decide) hc2_0
    (by rw [h2_0A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_1A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 1) =
      {3} := by
    ext y; rw [mem_newAscCandidates, s2_1.1, s2_1.2.1, s2_1.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_1D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 1) =
      {4, 5} := by
    ext y; rw [mem_newDescCandidates, s2_1.1, s2_1.2.2.1, s2_1.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_1 : chooseProcess G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 1) = (.desc, .asc) := by
    have h := chooseProcess_both_pos G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 1)
    rw [s2_1.2.2.2.2.2.1, s2_1.2.1, s2_1.2.2.1, s2_1.2.2.2.1, s2_1.2.2.2.2.1, h2_1A, h2_1D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s2_2 := fin6_desc_step (G := G₂) (policy := .guarded) (t := 1) (pool := {4, 5})
    (U' := {1, 2, 3, 4}) (CA' := {1, 2}) (CD' := {4}) (nextP := .asc) (xMax := 5)
    s2_1.1 s2_1.2.1 s2_1.2.2.1 s2_1.2.2.2.1 s2_1.2.2.2.2.1
    (by decide) hc2_1 (by rw [h2_1D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_2A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 2) =
      {3} := by
    ext y; rw [mem_newAscCandidates, s2_2.1, s2_2.2.1, s2_2.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_2D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 2) =
      {3} := by
    ext y; rw [mem_newDescCandidates, s2_2.1, s2_2.2.2.1, s2_2.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_2 : chooseProcess G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 2) = (.asc, .desc) := by
    have h := chooseProcess_both_pos G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 2)
    rw [s2_2.2.2.2.2.2.1, s2_2.2.1, s2_2.2.2.1, s2_2.2.2.2.1, s2_2.2.2.2.2.1, h2_2A, h2_2D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s2_3 := fin6_asc_step (G := G₂) (policy := .guarded) (t := 2) (pool := {1, 2, 3})
    (U' := {2, 3, 4}) (CA' := {2, 3}) (CD' := {4}) (nextP := .desc) (xMin := 1)
    s2_2.1 s2_2.2.1 s2_2.2.2.1 s2_2.2.2.2.1 s2_2.2.2.2.2.1
    (by decide) hc2_2 (by rw [h2_2A]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  refine ⟨s2_3.1, s2_3.2.1, s2_3.2.2.1, s2_3.2.2.2.1, s2_3.2.2.2.2.1, s2_3.2.2.2.2.2.1, ?_⟩
  rw [s2_3.2.2.2.2.2.2.1, s2_2.2.2.2.2.2.2.1, s2_1.2.2.2.2.2.2.1]
  simp [candidateSortSteps_zero, initSortState_roundSizes]

private lemma trace_guarded_G2 :
    totalAppearances (candidateSortState
      (switchListGraph 6 2 ([(5, 3), (0, 1), (4, 3), (4, 2)] ++ [(3, 2)]))
      (canonicalCmp 6) 2 2 .guarded) = 12 := by
  let es₂ : List (Fin 6 × Fin 6) := [(5, 3), (0, 1), (4, 3), (4, 2)] ++ [(3, 2)]
  let G₂ := switchListGraph 6 2 es₂
  have ⟨hdegIn₂, hdegOut₂⟩ := fin6_switchList_degs es₂ (by decide) (by decide) (by decide)
  have s2_3 := trace_guarded_G2_step3
  have h2_3A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 3) =
      ∅ := by
    ext y; rw [mem_newAscCandidates, s2_3.1, s2_3.2.1, s2_3.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_3D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 3) =
      {3} := by
    ext y; rw [mem_newDescCandidates, s2_3.1, s2_3.2.2.1, s2_3.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_3 : chooseProcess G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 3) = (.desc, .asc) := by
    have h := chooseProcess_both_pos G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 3)
    rw [s2_3.2.2.2.2.2.1, s2_3.2.1, s2_3.2.2.1, s2_3.2.2.2.1, s2_3.2.2.2.2.1, h2_3A, h2_3D,
      ascThreshold_eq, descThreshold_eq] at h
    dsimp only at h
    exact h (by decide) (by decide) (by decide) (by decide)
  have s2_4 := fin6_desc_step (G := G₂) (policy := .guarded) (t := 3) (pool := {3, 4})
    (U' := {2, 3}) (CA' := {2, 3}) (CD' := {3}) (nextP := .asc) (xMax := 4)
    s2_3.1 s2_3.2.1 s2_3.2.2.1 s2_3.2.2.2.1 s2_3.2.2.2.2.1
    (by decide) hc2_3 (by rw [h2_3D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_4A : newAscCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 4) =
      ∅ := by
    ext y; rw [mem_newAscCandidates, s2_4.1, s2_4.2.1, s2_4.2.2.2.1, ascThreshold_eq, hdegIn₂ y]
    fin_cases y <;> decide
  have h2_4D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 4) =
      ∅ := by
    ext y; rw [mem_newDescCandidates, s2_4.1, s2_4.2.2.1, s2_4.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_4 : chooseProcess G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 4) = (.desc, .desc) := by
    have h := chooseProcess_eq_of_opp_one G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 4)
    rw [s2_4.2.2.2.2.2.1, s2_4.2.1, s2_4.2.2.1, h2_4A, h2_4D] at h
    dsimp only at h
    exact h (by decide) (by decide)
  have s2_5 := fin6_desc_step (G := G₂) (policy := .guarded) (t := 4) (pool := {3})
    (U' := {2}) (CA' := {2}) (CD' := ∅) (nextP := .desc) (xMax := 3)
    s2_4.1 s2_4.2.1 s2_4.2.2.1 s2_4.2.2.2.1 s2_4.2.2.2.2.1
    (by decide) hc2_4 (by rw [h2_4D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  have h2_5D : newDescCandidates G₂ 2 (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 5) =
      {2} := by
    ext y; rw [mem_newDescCandidates, s2_5.1, s2_5.2.2.1, s2_5.2.2.2.2.1, descThreshold_eq,
      hdegOut₂ y]
    fin_cases y <;> decide
  have hc2_5 : chooseProcess G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 5) = (.desc, .desc) := by
    have h := chooseProcess_eq_of_cur_one G₂ 2 2 .guarded
      (candidateSortSteps G₂ (canonicalCmp 6) 2 2 .guarded 5)
    rw [s2_5.2.2.2.2.2.1, s2_5.2.2.1, h2_5D] at h
    dsimp only at h
    exact h (by decide)
  have s2_6 := fin6_desc_step (G := G₂) (policy := .guarded) (t := 5) (pool := {2})
    (U' := ∅) (CA' := ∅) (CD' := ∅) (nextP := .desc) (xMax := 2)
    s2_5.1 s2_5.2.1 s2_5.2.2.1 s2_5.2.2.2.1 s2_5.2.2.2.2.1
    (by decide) hc2_5 (by rw [h2_5D]; decide) (by decide) (by intro y hy; fin_cases y <;> simp_all)
    (by decide) (by decide) (by decide)
  rw [candidateSort_totalAppearances_eq_sum_roundSizes, candidateSortState_eq,
    s2_6.2.2.2.2.2.2.1, s2_5.2.2.2.2.2.2.1, s2_4.2.2.2.2.2.2.1, s2_3.2.2.2.2.2.2]
  simp

/-- **Disproof of pairwise Proposition 3.5 `+2` increment (`monotonicity-appearances`,
`main.tex:377-383`) even under `StepPolicy.guarded`**: there exist intermediate graphs `G₁, G₂` on
`Fin 6` with $\nu_+ = \nu_- = 2$ such that `G₂` is obtained from `G₁` by switching a single
two-cycle, yet $\mathrm{app}(G_2) = 12 > 11 = \mathrm{app}(G_1) + 2$. -/
theorem prop_monotonicity_guarded_step_counterexample :
    ∃ G₁ G₂ : Digraph (Fin 6), ∃ (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      HasKAmbiguousSimpleEdges G₁ (canonicalVal 6) 2 2 4 ∧
      HasKAmbiguousSimpleEdges G₂ (canonicalVal 6) 2 2 5 ∧
      ObtainedBySwitching G₁ G₂ 1 ∧
      totalAppearances (candidateSortState G₁ (canonicalCmp 6) 2 2 .guarded) + 2 <
        totalAppearances (candidateSortState G₂ (canonicalCmp 6) 2 2 .guarded) := by
  let es₁ : List (Fin 6 × Fin 6) := [(5, 3), (0, 1), (4, 3), (4, 2)]
  let es₂ : List (Fin 6 × Fin 6) := es₁ ++ [(3, 2)]
  have hv₁ : ∀ p ∈ es₁, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ 2 := by decide
  have hn₁ : es₁.Nodup := by decide
  have ha₁ : ∀ p ∈ es₁, (p.2, p.1) ∉ es₁ := by decide
  have hv₂ : ∀ p ∈ es₂, p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val ≤ 2 := by decide
  have hn₂ : es₂.Nodup := by decide
  have ha₂ : ∀ p ∈ es₂, (p.2, p.1) ∉ es₂ := by decide
  refine ⟨switchListGraph 6 2 es₁, switchListGraph 6 2 es₂, inferInstance, inferInstance,
    hasKAmbiguousSimpleEdges_switchListGraph 6 2 es₁ hv₁ hn₁ ha₁,
    hasKAmbiguousSimpleEdges_switchListGraph 6 2 es₂ hv₂ hn₂ ha₂,
    obtainedBySwitching_switchListGraph_append_one 6 2 es₁ 3 2 hv₁ ha₁ (by decide)
      (by decide) (by decide), ?_⟩
  rw [trace_guarded_G1, trace_guarded_G2]
  omega

end Papers.arxiv_2310_14113
