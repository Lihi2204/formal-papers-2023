module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarHardnessDefs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Path-Level Semantics of the `HWord → PCTL*(◇,□)` DAG Reduction (Theorem 3)

Proves validity, implication-freeness, and the exact six-clause path satisfaction characterization
for `hardDAGNonempty` on `hardDTMC q` by verifying each stage `hardStage12` through `hardStage6`.

## Main results

* `Papers.arxiv_2306_05806.hardDAGNonempty_path_iff`
-/

public section

namespace Papers.arxiv_2306_05806

open Cslib.Complexity.NCL
open scoped Papers.arxiv_2306_05806

private def IsExt (a b : List StarDAGNode) : Prop := ∃ e, b = a ++ e

private theorem IsExt.refl (a : List StarDAGNode) : IsExt a a := ⟨[], by simp⟩

private theorem IsExt.trans {a b c : List StarDAGNode} (h1 : IsExt a b) (h2 : IsExt b c) :
    IsExt a c := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by simp⟩

private theorem IsExt.pushNode (nds : List StarDAGNode) (nd : StarDAGNode) :
    IsExt nds (pushNode nds nd).1 := ⟨[nd], rfl⟩

private theorem IsExt.pushChain (nds : List StarDAGNode) (f : ℕ → ℕ → StarDAGNode)
    (init : ℕ) (xs : List ℕ) :
    IsExt nds (pushChain nds f init xs).1 := ⟨chainFrom f nds.length init xs, rfl⟩

private theorem getD_append_singleton_length (nds : List StarDAGNode) (nd : StarDAGNode) :
    (nds ++ [nd]).getD nds.length (.stateAtom 0) = nd := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

private theorem getD_append_left_of_lt (a b : List StarDAGNode) {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i (.stateAtom 0) = a.getD i (.stateAtom 0) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
    List.getD_eq_getElem _ _ hi]

private def PathIdx (nds : List StarDAGNode) (i : ℕ) : Prop :=
  i < nds.length ∧ (nds.getD i (.stateAtom 0)).isState = false

private theorem IsExt.pathIdx {a b : List StarDAGNode} (h : IsExt a b) {i : ℕ}
    (hi : PathIdx a i) : PathIdx b i := by
  rcases h with ⟨e, rfl⟩
  have hlt : i < a.length := hi.1
  exact ⟨by simp; omega, by rw [getD_append_left_of_lt a e hlt]; exact hi.2⟩

private theorem IsExt.unfoldPath {a b : List StarDAGNode} (h : IsExt a b) {i : ℕ}
    (hi : i < a.length) :
    PCTLStarDAG.unfoldPath b i = PCTLStarDAG.unfoldPath a i := by
  rcases h with ⟨e, rfl⟩
  exact (unfold_prefix_eq i hi).2

private theorem pathIdx_pushNode (nds : List StarDAGNode) (nd : StarDAGNode)
    (hp : nd.isState = false) :
    PathIdx (pushNode nds nd).1 (pushNode nds nd).2 := by
  refine ⟨by simp [pushNode], ?_⟩
  simp only [pushNode]
  rw [getD_append_singleton_length]
  exact hp

private theorem sat_pushNode_neg {n : ℕ} (M : DTMC (Fin n) ℕ) (nds : List StarDAGNode)
    {a : ℕ} (ha : a < nds.length) (π : ℕ → Fin n) :
    (PCTLStarDAG.unfoldPath (pushNode nds (.pathNeg a)).1
      (pushNode nds (.pathNeg a)).2).Sat M π ↔
      ¬ (PCTLStarDAG.unfoldPath nds a).Sat M π := by
  simp only [pushNode]
  rw [PCTLStarDAG.unfoldPath, getD_append_singleton_length]
  simp only [ha, ↓reduceDIte, PCTLStarPath.Sat, (unfold_prefix_eq a ha).2]

private theorem sat_pushNode_and {n : ℕ} (M : DTMC (Fin n) ℕ) (nds : List StarDAGNode)
    {a b : ℕ} (ha : a < nds.length) (hb : b < nds.length) (π : ℕ → Fin n) :
    (PCTLStarDAG.unfoldPath (pushNode nds (.pathAnd a b)).1
      (pushNode nds (.pathAnd a b)).2).Sat M π ↔
      (PCTLStarDAG.unfoldPath nds a).Sat M π ∧ (PCTLStarDAG.unfoldPath nds b).Sat M π := by
  simp only [pushNode]
  rw [PCTLStarDAG.unfoldPath, getD_append_singleton_length]
  simp only [ha, hb, and_self, ↓reduceDIte, PCTLStarPath.Sat, (unfold_prefix_eq a ha).2,
    (unfold_prefix_eq b hb).2]

private theorem sat_pushNode_or {n : ℕ} (M : DTMC (Fin n) ℕ) (nds : List StarDAGNode)
    {a b : ℕ} (ha : a < nds.length) (hb : b < nds.length) (π : ℕ → Fin n) :
    (PCTLStarDAG.unfoldPath (pushNode nds (.pathOr a b)).1
      (pushNode nds (.pathOr a b)).2).Sat M π ↔
      (PCTLStarDAG.unfoldPath nds a).Sat M π ∨ (PCTLStarDAG.unfoldPath nds b).Sat M π := by
  simp only [pushNode]
  rw [PCTLStarDAG.unfoldPath, getD_append_singleton_length]
  simp only [ha, hb, and_self, ↓reduceDIte, PCTLStarPath.Sat, (unfold_prefix_eq a ha).2,
    (unfold_prefix_eq b hb).2]

private theorem sat_pushNode_always {n : ℕ} (M : DTMC (Fin n) ℕ) (nds : List StarDAGNode)
    {a : ℕ} (ha : a < nds.length) (π : ℕ → Fin n) :
    (PCTLStarDAG.unfoldPath (pushNode nds (.pathAlways a)).1
      (pushNode nds (.pathAlways a)).2).Sat M π ↔
      ∀ u, (PCTLStarDAG.unfoldPath nds a).Sat M (DTMC.suffixPath π u) := by
  simp only [pushNode]
  rw [PCTLStarDAG.unfoldPath, getD_append_singleton_length]
  simp only [ha, ↓reduceDIte, PCTLStarPath.Sat, (unfold_prefix_eq a ha).2]

private theorem sat_pushNode_eventually {n : ℕ} (M : DTMC (Fin n) ℕ) (nds : List StarDAGNode)
    {a : ℕ} (ha : a < nds.length) (π : ℕ → Fin n) :
    (PCTLStarDAG.unfoldPath (pushNode nds (.pathEventually a)).1
      (pushNode nds (.pathEventually a)).2).Sat M π ↔
      ∃ u, (PCTLStarDAG.unfoldPath nds a).Sat M (DTMC.suffixPath π u) := by
  simp only [pushNode]
  rw [PCTLStarDAG.unfoldPath, getD_append_singleton_length]
  simp only [ha, ↓reduceDIte, PCTLStarPath.Sat, (unfold_prefix_eq a ha).2]

private theorem sat_pushNode_probGt0 {n : ℕ} (M : DTMC (Fin n) ℕ) (nds : List StarDAGNode)
    {a : ℕ} (ha : a < nds.length) (s : Fin n) :
    (PCTLStarDAG.unfoldState (pushNode nds (.stateProb .gt 0 a)).1
      (pushNode nds (.stateProb .gt 0 a)).2).Sat M s ↔
      0 < M.prob s {π | (PCTLStarDAG.unfoldPath nds a).Sat M π} := by
  simp only [pushNode]
  rw [PCTLStarDAG.unfoldState, getD_append_singleton_length]
  simp only [ha, ↓reduceDIte, PCTLStarState.Sat, CompOp.eval_gt, Rat.cast_zero,
    (unfold_prefix_eq a ha).2]

private theorem hardBaseNodes_pathIdx_four (q m : ℕ) :
    PathIdx (hardBaseNodes q m) 4 := by
  obtain ⟨_, hlen, h4p, _, _⟩ := hardBaseNodes_ok q m
  exact ⟨by omega, h4p⟩

private theorem hardBaseNodes_pathIdx_five (q m : ℕ) :
    PathIdx (hardBaseNodes q m) 5 := by
  obtain ⟨_, hlen, _, h5p, _⟩ := hardBaseNodes_ok q m
  exact ⟨by omega, h5p⟩

private theorem hardBaseNodes_pathIdx_at (q m r a : ℕ) (hr : r ≤ 2 * (m + 1)) (ha : a < q + 2) :
    PathIdx (hardBaseNodes q m) (hardIdxAt q r a) :=
  (hardBaseNodes_ok q m).2.2.2.2 r hr a ha

private theorem sat_ext_four {q m : ℕ} {nds : List StarDAGNode}
    (hext : IsExt (hardBaseNodes q m) nds) (π : ℕ → Fin (q + 2)) :
    (PCTLStarDAG.unfoldPath nds 4).Sat ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ True := by
  rw [hext.unfoldPath (hardBaseNodes_pathIdx_four q m).1, (hardBaseNodes_sat q m π).1]

private theorem sat_ext_five {q m : ℕ} {nds : List StarDAGNode}
    (hext : IsExt (hardBaseNodes q m) nds) (π : ℕ → Fin (q + 2)) :
    (PCTLStarDAG.unfoldPath nds 5).Sat ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ False := by
  rw [hext.unfoldPath (hardBaseNodes_pathIdx_five q m).1, (hardBaseNodes_sat q m π).2.1]

private theorem sat_ext_at {q m r a : ℕ} {nds : List StarDAGNode}
    (hext : IsExt (hardBaseNodes q m) nds) (hr : r ≤ 2 * (m + 1)) (ha : a < q + 2)
    (π : ℕ → Fin (q + 2)) :
    (PCTLStarDAG.unfoldPath nds (hardIdxAt q r a)).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ (π r).1 = a := by
  rw [hext.unfoldPath (hardBaseNodes_pathIdx_at q m r a hr ha).1,
    (hardBaseNodes_sat q m π).2.2 r hr a ha]

private theorem pushChain_and_spec {q m : ℕ} {nds : List StarDAGNode}
    (hext0 : IsExt (hardBaseNodes q m) nds) (hok : PrefixOK (q + 2) nds) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, PathIdx nds x) :
    let res := pushChain nds StarDAGNode.pathAnd 4 xs
    IsExt nds res.1 ∧ PrefixOK (q + 2) res.1 ∧ PathIdx res.1 res.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath res.1 res.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∀ x ∈ xs, (PCTLStarDAG.unfoldPath nds x).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π := by
  have h4 := hext0.pathIdx (hardBaseNodes_pathIdx_four q m)
  obtain ⟨hok', hr_lt, hr_p⟩ := prefixOK_pushChain_and hok h4.1 h4.2 hxs
  refine ⟨IsExt.pushChain .., hok', ⟨hr_lt, hr_p⟩, fun π => ?_⟩
  have h := sat_pushChain_and ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π h4.1
    (fun x hx => (hxs x hx).1)
  dsimp only at h
  rw [h, sat_ext_four hext0 π, true_and]

private theorem pushChain_or_spec {q m : ℕ} {nds : List StarDAGNode}
    (hext0 : IsExt (hardBaseNodes q m) nds) (hok : PrefixOK (q + 2) nds) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, PathIdx nds x) :
    let res := pushChain nds StarDAGNode.pathOr 5 xs
    IsExt nds res.1 ∧ PrefixOK (q + 2) res.1 ∧ PathIdx res.1 res.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath res.1 res.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∃ x ∈ xs, (PCTLStarDAG.unfoldPath nds x).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π := by
  have h5 := hext0.pathIdx (hardBaseNodes_pathIdx_five q m)
  obtain ⟨hok', hr_lt, hr_p⟩ := prefixOK_pushChain_or hok h5.1 h5.2 hxs
  refine ⟨IsExt.pushChain .., hok', ⟨hr_lt, hr_p⟩, fun π => ?_⟩
  have h := sat_pushChain_or ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π h5.1
    (fun x hx => (hxs x hx).1)
  dsimp only at h
  rw [h, sat_ext_five hext0 π, false_or]

private theorem foldl_range_spec {q : ℕ}
    (step : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ)
    (P : ℕ → (ℕ → Fin (q + 2)) → Prop)
    (nds0 : List StarDAGNode) (n : ℕ)
    (hok0 : PrefixOK (q + 2) nds0)
    (hstep : ∀ nds idxs j, j < n → IsExt nds0 nds → PrefixOK (q + 2) nds →
      ∃ nds' r, step (nds, idxs) j = (nds', idxs ++ [r]) ∧ IsExt nds nds' ∧
        PrefixOK (q + 2) nds' ∧ PathIdx nds' r ∧
        ∀ π, (PCTLStarDAG.unfoldPath nds' r).Sat
          ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ P j π) :
    let res := (List.range n).foldl step (nds0, [])
    IsExt nds0 res.1 ∧ res.2.length = n ∧ PrefixOK (q + 2) res.1 ∧
    ∀ j < n, PathIdx res.1 (res.2.getD j 0) ∧
      ∀ π, (PCTLStarDAG.unfoldPath res.1 (res.2.getD j 0)).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ P j π := by
  suffices ∀ k ≤ n,
      let res := (List.range k).foldl step (nds0, [])
      IsExt nds0 res.1 ∧ res.2.length = k ∧ PrefixOK (q + 2) res.1 ∧
      ∀ j < k, PathIdx res.1 (res.2.getD j 0) ∧
        ∀ π, (PCTLStarDAG.unfoldPath res.1 (res.2.getD j 0)).Sat
          ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ P j π from this n le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨IsExt.refl _, rfl, hok0, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨hext_k, hlen_k, hok_k, hsem_k⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl step (nds0, [])
    obtain ⟨nds', r, hst1, hext1, hok1', hr_p, hr_sat⟩ :=
      hstep st.1 st.2 k (by omega) hext_k hok_k
    have hpair : (st.1, st.2) = st := rfl
    rw [← hpair, hst1]
    refine ⟨hext_k.trans hext1, by simp [hlen_k], hok1', fun j hj => ?_⟩
    by_cases hjk : j < k
    · obtain ⟨hp_j, hsat_j⟩ := hsem_k j hjk
      have hget_j : (st.2 ++ [r]).getD j 0 = st.2.getD j 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hlen_k]; omega),
          List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
      rw [hget_j]
      exact ⟨hext1.pathIdx hp_j, fun π => by rw [hext1.unfoldPath hp_j.1]; exact hsat_j π⟩
    · have hjeq : j = k := by omega
      subst j
      have hget_k : (st.2 ++ [r]).getD k 0 = r := by
        rw [List.getD_eq_getElem _ _ (by simp [hlen_k]),
          List.getElem_append_right (by omega)]; simp [hlen_k]
      rw [hget_k]
      exact ⟨hr_p, hr_sat⟩

private theorem foldl_pushPair_spec {q m : ℕ} {α : Type}
    (f1 f2 : α → ℕ) (g1 g2 : α → ℕ)
    (nds0 : List StarDAGNode) (hext0 : IsExt (hardBaseNodes q m) nds0)
    (hok0 : PrefixOK (q + 2) nds0) (xs : List α)
    (hxs : ∀ x ∈ xs, f1 x ≤ 2 * (m + 1) ∧ g1 x < q + 2 ∧ f2 x ≤ 2 * (m + 1) ∧ g2 x < q + 2) :
    let res := xs.foldl (fun (acc : List StarDAGNode × List ℕ) x =>
      let r := pushNode acc.1 (.pathAnd (hardIdxAt q (f1 x) (g1 x))
        (hardIdxAt q (f2 x) (g2 x)))
      (r.1, acc.2 ++ [r.2])) (nds0, [])
    IsExt nds0 res.1 ∧ PrefixOK (q + 2) res.1 ∧
    (∀ r ∈ res.2, PathIdx res.1 r) ∧
    (∀ π, (∃ r ∈ res.2, (PCTLStarDAG.unfoldPath res.1 r).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π) ↔
      ∃ x ∈ xs, (π (f1 x)).1 = g1 x ∧ (π (f2 x)).1 = g2 x) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨IsExt.refl _, hok0, by simp, fun π => by simp⟩
  | append_singleton xs x ih =>
    obtain ⟨hext1, hok1, hrs_ok, hrs_sat⟩ := ih (fun y hy => hxs y (by simp [hy]))
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := xs.foldl (fun (acc : List StarDAGNode × List ℕ) x =>
      let r := pushNode acc.1 (.pathAnd (hardIdxAt q (f1 x) (g1 x))
        (hardIdxAt q (f2 x) (g2 x)))
      (r.1, acc.2 ++ [r.2])) (nds0, [])
    obtain ⟨hf1, hg1, hf2, hg2⟩ := hxs x (by simp)
    have hbase := hext0.trans hext1
    have ha1 := hbase.pathIdx (hardBaseNodes_pathIdx_at q m (f1 x) (g1 x) hf1 hg1)
    have ha2 := hbase.pathIdx (hardBaseNodes_pathIdx_at q m (f2 x) (g2 x) hf2 hg2)
    let nd := StarDAGNode.pathAnd (hardIdxAt q (f1 x) (g1 x)) (hardIdxAt q (f2 x) (g2 x))
    have hok2 : PrefixOK (q + 2) (pushNode st.1 nd).1 :=
      prefixOK_pushNode hok1 ⟨ha1.1, ha2.1, ha1.2, ha2.2⟩ trivial
    have hext2 : IsExt st.1 (pushNode st.1 nd).1 := IsExt.pushNode _ _
    have hr_ok : PathIdx (pushNode st.1 nd).1 (pushNode st.1 nd).2 :=
      pathIdx_pushNode st.1 nd rfl
    refine ⟨hext1.trans hext2, hok2, ?_, fun π => ?_⟩
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hext2.pathIdx (hrs_ok r hr)
      · exact hr_ok
    · have hr_sat : (PCTLStarDAG.unfoldPath (pushNode st.1 nd).1 (pushNode st.1 nd).2).Sat
          ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
          (π (f1 x)).1 = g1 x ∧ (π (f2 x)).1 = g2 x := by
        rw [sat_pushNode_and _ st.1 ha1.1 ha2.1 π, sat_ext_at hbase hf1 hg1 π,
          sat_ext_at hbase hf2 hg2 π]
      constructor
      · rintro ⟨r, hr, hsat⟩
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · rw [hext2.unfoldPath (hrs_ok r hr).1] at hsat
          obtain ⟨y, hy, h1, h2⟩ := (hrs_sat π).mp ⟨r, hr, hsat⟩
          exact ⟨y, by simp [hy], h1, h2⟩
        · exact ⟨x, by simp, hr_sat.mp hsat⟩
      · rintro ⟨y, hy, h1, h2⟩
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · obtain ⟨r, hr, hsat⟩ := (hrs_sat π).mpr ⟨y, hy, h1, h2⟩
          exact ⟨r, by simp [hr], by rw [hext2.unfoldPath (hrs_ok r hr).1]; exact hsat⟩
        · exact ⟨(pushNode st.1 nd).2, by simp [nd], hr_sat.mpr ⟨h1, h2⟩⟩

private theorem pushAlwaysGuard_spec {q m : ℕ} {nds : List StarDAGNode}
    {idxNotHash idxX : ℕ} (hext0 : IsExt (hardBaseNodes q m) nds)
    (hok : PrefixOK (q + 2) nds) (hnh : PathIdx nds idxNotHash) (hx : PathIdx nds idxX)
    {P : (ℕ → Fin (q + 2)) → Prop}
    (hnh_sat : ∀ π, (PCTLStarDAG.unfoldPath nds idxNotHash).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ (π 0).1 ≠ q)
    (hx_sat : ∀ π, (PCTLStarDAG.unfoldPath nds idxX).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ P π) :
    let p1 := pushNode nds (.pathOr (hardIdxAt q 1 (q + 1)) idxX)
    let p2 := pushNode p1.1 (.pathOr idxNotHash p1.2)
    let p3 := pushNode p2.1 (.pathAlways p2.2)
    IsExt nds p3.1 ∧ PrefixOK (q + 2) p3.1 ∧ PathIdx p3.1 p3.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath p3.1 p3.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨ P (DTMC.suffixPath π u) := by
  have hd1 := hext0.pathIdx (hardBaseNodes_pathIdx_at q m 1 (q + 1) (by omega) (by omega))
  let p1 := pushNode nds (.pathOr (hardIdxAt q 1 (q + 1)) idxX)
  have hext1 : IsExt nds p1.1 := IsExt.pushNode _ _
  have hok1 : PrefixOK (q + 2) p1.1 := prefixOK_pushNode hok ⟨hd1.1, hx.1, hd1.2, hx.2⟩ trivial
  have hi1 : PathIdx p1.1 p1.2 := pathIdx_pushNode _ _ rfl
  have hnh1 : PathIdx p1.1 idxNotHash := hext1.pathIdx hnh
  let p2 := pushNode p1.1 (.pathOr idxNotHash p1.2)
  have hext2 : IsExt p1.1 p2.1 := IsExt.pushNode _ _
  have hok2 : PrefixOK (q + 2) p2.1 := prefixOK_pushNode hok1 ⟨hnh1.1, hi1.1, hnh1.2, hi1.2⟩ trivial
  have hi2 : PathIdx p2.1 p2.2 := pathIdx_pushNode _ _ rfl
  let p3 := pushNode p2.1 (.pathAlways p2.2)
  have hext3 : IsExt p2.1 p3.1 := IsExt.pushNode _ _
  have hok3 : PrefixOK (q + 2) p3.1 := prefixOK_pushNode hok2 ⟨hi2.1, hi2.2⟩ trivial
  have hi3 : PathIdx p3.1 p3.2 := pathIdx_pushNode _ _ rfl
  refine ⟨(hext1.trans hext2).trans hext3, hok3, hi3, fun π => ?_⟩
  rw [sat_pushNode_always _ p2.1 hi2.1 π]
  refine forall_congr' fun u => ?_
  set π' := DTMC.suffixPath π u
  rw [sat_pushNode_or _ p1.1 hnh1.1 hi1.1 π', hext1.unfoldPath hnh.1, hnh_sat π',
    sat_pushNode_or _ nds hd1.1 hx.1 π', sat_ext_at hext0 (by omega) (by omega) π', hx_sat π',
    ← imp_iff_not_or]
  simp only [π', DTMC.suffixPath_apply, Nat.add_zero]
  rfl

/-! ### Stage-by-Stage Specifications for `hardStage12` .. `hardStage6` -/

private theorem hardStage12_spec (q : ℕ) (sN : List ℕ)
    (hsN_lt : ∀ j < sN.length, sN.getD j 0 < q) :
    let m := sN.length
    let B := m + 1
    let r := hardStage12 q sN
    let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
    IsExt (hardBaseNodes q m) r.1 ∧ PrefixOK (q + 2) r.1 ∧
    PathIdx r.1 r.2.1 ∧ PathIdx r.1 r.2.2.1 ∧ PathIdx r.1 r.2.2.2 ∧
    (∀ π, (PCTLStarDAG.unfoldPath r.1 r.2.1).Sat M π ↔ (π 0).1 ≠ q) ∧
    (∀ π, (PCTLStarDAG.unfoldPath r.1 r.2.2.1).Sat M π ↔ ∃ T, (π T).1 = q + 1) ∧
    (∀ π, (PCTLStarDAG.unfoldPath r.1 r.2.2.2).Sat M π ↔
      (π 0).1 = q ∧ (π B).1 = q ∧ ∀ j < m, (π (j + 1)).1 = sN.getD j 0) := by
  dsimp only
  rw [hardStage12_eq]
  dsimp only
  let m := sN.length
  let B := m + 1
  let n0 := hardBaseNodes q m
  have hok0 : PrefixOK (q + 2) n0 := (hardBaseNodes_ok q m).1
  have he00 : IsExt n0 n0 := IsExt.refl n0
  let p1 := pushNode n0 (.pathNeg (hardIdxAt q 0 q))
  have he01 : IsExt n0 p1.1 := IsExt.pushNode _ _
  have hok1 : PrefixOK (q + 2) p1.1 :=
    prefixOK_pushNode hok0 (hardBaseNodes_pathIdx_at q m 0 q (by omega) (by omega)) trivial
  have hnh1 : PathIdx p1.1 p1.2 := pathIdx_pushNode _ _ rfl
  have hsat_nh : ∀ π, (PCTLStarDAG.unfoldPath p1.1 p1.2).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ (π 0).1 ≠ q := fun π => by
    rw [sat_pushNode_neg _ n0 (hardBaseNodes_pathIdx_at q m 0 q (by omega) (by omega)).1 π,
      sat_ext_at he00 (by omega) (by omega) π]
  let p2 := pushNode p1.1 (.pathEventually (hardIdxAt q 0 (q + 1)))
  have he12 : IsExt p1.1 p2.1 := IsExt.pushNode _ _
  have he02 : IsExt n0 p2.1 := he01.trans he12
  have hd0_1 := he01.pathIdx (hardBaseNodes_pathIdx_at q m 0 (q + 1) (by omega) (by omega))
  have hok2 : PrefixOK (q + 2) p2.1 := prefixOK_pushNode hok1 hd0_1 trivial
  have hc1_2 : PathIdx p2.1 p2.2 := pathIdx_pushNode _ _ rfl
  have hsat_c1 : ∀ π, (PCTLStarDAG.unfoldPath p2.1 p2.2).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ ∃ T, (π T).1 = q + 1 := fun π => by
    rw [sat_pushNode_eventually _ p1.1 hd0_1.1 π]
    refine exists_congr fun T => ?_
    have h := sat_ext_at he01 (r := 0) (a := q + 1) (by omega) (by omega) (DTMC.suffixPath π T)
    exact h.trans (by change (π (T + 0)).1 = q + 1 ↔ _; simp only [add_zero])
  let startList := [hardIdxAt q 0 q, hardIdxAt q B q] ++
    (List.range m).map fun j => hardIdxAt q (j + 1) (sN.getD j 0)
  have hstart_ok : ∀ x ∈ startList, PathIdx p2.1 x := by
    intro x hx
    simp only [startList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with (rfl | rfl) | ⟨j, hj, rfl⟩
    · exact he02.pathIdx (hardBaseNodes_pathIdx_at q m 0 q (by omega) (by omega))
    · exact he02.pathIdx (hardBaseNodes_pathIdx_at q m B q (by omega) (by omega))
    · exact he02.pathIdx
        (hardBaseNodes_pathIdx_at q m (j + 1) _ (by omega) (by have := hsN_lt j hj; omega))
  obtain ⟨he23, hok3, hc2_3, hsat_c2'⟩ := pushChain_and_spec he02 hok2 startList hstart_ok
  have he13 : IsExt p1.1 (pushChain p2.1 StarDAGNode.pathAnd 4 startList).1 := he12.trans he23
  refine ⟨he02.trans he23, hok3, he13.pathIdx hnh1, he23.pathIdx hc1_2, hc2_3,
    fun π => by rw [he13.unfoldPath hnh1.1]; exact hsat_nh π,
    fun π => by rw [he23.unfoldPath hc1_2.1]; exact hsat_c1 π, fun π => ?_⟩
  rw [hsat_c2' π]
  simp only [startList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range]
  constructor
  · intro h
    refine ⟨(sat_ext_at he02 (by omega) (by omega) π).mp (h _ (Or.inl (Or.inl rfl))),
      (sat_ext_at he02 (by omega) (by omega) π).mp (h _ (Or.inl (Or.inr rfl))), fun j hj => ?_⟩
    exact (sat_ext_at he02 (by omega) (by have := hsN_lt j hj; omega) π).mp
      (h _ (Or.inr ⟨j, hj, rfl⟩))
  · rintro ⟨h0, hB, hj⟩ x hx
    rcases hx with (rfl | rfl) | ⟨j, hjm, rfl⟩
    · exact (sat_ext_at he02 (by omega) (by omega) π).mpr h0
    · exact (sat_ext_at he02 (by omega) (by omega) π).mpr hB
    · exact (sat_ext_at he02 (by omega) (by have := hsN_lt j hjm; omega) π).mpr (hj j hjm)

private theorem hardStage3_spec (q m : ℕ) (n3 : List StarDAGNode) (idxNotHash : ℕ)
    (he03 : IsExt (hardBaseNodes q m) n3) (hok3 : PrefixOK (q + 2) n3)
    (hnh3 : PathIdx n3 idxNotHash)
    (hsat_nh : ∀ π, (PCTLStarDAG.unfoldPath n3 idxNotHash).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ (π 0).1 ≠ q) :
    let r := hardStage3 q m n3 idxNotHash
    IsExt n3 r.1 ∧ PrefixOK (q + 2) r.1 ∧ PathIdx r.1 r.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath r.1 r.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨
        ((π (u + (m + 1))).1 = q ∧ ∀ j < m, (π (u + j + 1)).1 < q) := by
  dsimp only
  rw [hardStage3_eq]
  dsimp only
  let B := m + 1
  let stepLet : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc j =>
    let p := pushChain acc.1 StarDAGNode.pathOr 5
      ((List.range q).map fun a => hardIdxAt q (j + 1) a)
    (p.1, acc.2 ++ [p.2])
  let p4 := (List.range m).foldl stepLet (n3, [])
  obtain ⟨he34, hlet_len, hok4, hlet_sem⟩ := foldl_range_spec stepLet
    (fun j π => (π (j + 1)).1 < q) n3 m hok3 fun nds idxs j hj hext hok => by
      have hbase := he03.trans hext
      have hxs : ∀ x ∈ (List.range q).map (fun a => hardIdxAt q (j + 1) a), PathIdx nds x := by
        intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hbase.pathIdx
          (hardBaseNodes_pathIdx_at q m (j + 1) a (by omega)
            (by have := List.mem_range.mp ha; omega))
      obtain ⟨he', hok', hr_p, hr_sat⟩ := pushChain_or_spec hbase hok _ hxs
      refine ⟨(pushChain nds StarDAGNode.pathOr 5 _).1,
        (pushChain nds StarDAGNode.pathOr 5 _).2, rfl, he', hok', hr_p, fun π => ?_⟩
      rw [hr_sat π]
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hsat⟩
        have := (sat_ext_at hbase (by omega) (by omega) π).mp hsat; omega
      · intro hlt
        exact ⟨_, ⟨(π (j + 1)).1, hlt, rfl⟩,
          (sat_ext_at hbase (by omega) (by omega) π).mpr rfl⟩
  change p4.2.length = m at hlet_len
  have he04 : IsExt (hardBaseNodes q m) p4.1 := he03.trans he34
  have hlet_in4 : ∀ x ∈ hardIdxAt q B q :: p4.2, PathIdx p4.1 x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he04.pathIdx (hardBaseNodes_pathIdx_at q m B q (by omega) (by omega))
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ 0 hj]
      exact (hlet_sem j (by omega)).1
  let p5 := pushChain p4.1 StarDAGNode.pathAnd 4 (hardIdxAt q B q :: p4.2)
  obtain ⟨he45, hok5, hallLet_p, hallLet_sat'⟩ :=
    pushChain_and_spec he04 hok4 (hardIdxAt q B q :: p4.2) hlet_in4
  have he35 : IsExt n3 p5.1 := he34.trans he45
  have he05 : IsExt (hardBaseNodes q m) p5.1 := he04.trans he45
  have hallLet_sat : ∀ π, (PCTLStarDAG.unfoldPath p5.1 p5.2).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      (π B).1 = q ∧ ∀ j < m, (π (j + 1)).1 < q := fun π => by
    rw [hallLet_sat' π]
    constructor
    · intro h
      refine ⟨(sat_ext_at he04 (by omega) (by omega) π).mp (h _ List.mem_cons_self),
        fun j hj => ?_⟩
      have hj' : j < p4.2.length := by omega
      have hm1 := h _ (List.mem_cons_of_mem _ (List.getElem_mem hj'))
      rw [← List.getD_eq_getElem _ 0 hj'] at hm1
      exact (hlet_sem j hj).2 π |>.mp hm1
    · rintro ⟨hB, hlet⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (sat_ext_at he04 (by omega) (by omega) π).mpr hB
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        rw [← List.getD_eq_getElem _ 0 hj]
        exact (hlet_sem j (by omega)).2 π |>.mpr (hlet j (by omega))
  obtain ⟨he58, hok8, hc3_8, hsat_c3'⟩ := pushAlwaysGuard_spec he05 hok5 (he35.pathIdx hnh3)
    hallLet_p (fun π => by rw [he35.unfoldPath hnh3.1]; exact hsat_nh π) hallLet_sat
  refine ⟨he35.trans he58, hok8, hc3_8, fun (π : ℕ → Fin (q + 2)) => ?_⟩
  rw [hsat_c3' π]
  simp [B, DTMC.suffixPath_apply, Nat.add_assoc]

private theorem hardStage4_spec (q m : ℕ) (adj : ℕ → ℕ → Bool) (n8 : List StarDAGNode)
    (idxNotHash : ℕ) (he08 : IsExt (hardBaseNodes q m) n8) (hok8 : PrefixOK (q + 2) n8)
    (hnh8 : PathIdx n8 idxNotHash)
    (hsat_nh : ∀ π, (PCTLStarDAG.unfoldPath n8 idxNotHash).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ (π 0).1 ≠ q) :
    let r := hardStage4 q m adj n8 idxNotHash
    IsExt n8 r.1 ∧ PrefixOK (q + 2) r.1 ∧ PathIdx r.1 r.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath r.1 r.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨
        ∀ j < m - 1, ∃ a < q, ∃ b < q, adj a b = true ∧
          (π (u + j + 1)).1 = a ∧ (π (u + j + 2)).1 = b := by
  dsimp only
  rw [hardStage4_eq]
  dsimp only
  let edgePairs : List (ℕ × ℕ) :=
    ((List.range q).flatMap fun a => (List.range q).map fun b => (a, b)).filter
      fun p => adj p.1 p.2
  have hedgePairs_mem : ∀ p, p ∈ edgePairs ↔ p.1 < q ∧ p.2 < q ∧ adj p.1 p.2 = true := by
    intro ⟨a, b⟩
    simp [edgePairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, and_assoc]
  let stepEdge : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc j =>
    let q1 := edgePairs.foldl (fun (acc2 : List StarDAGNode × List ℕ) p =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (j + 1) p.1) (hardIdxAt q (j + 2) p.2))
      (r.1, acc2.2 ++ [r.2])) (acc.1, [])
    let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
    (q2.1, acc.2 ++ [q2.2])
  let p9 := (List.range (m - 1)).foldl stepEdge (n8, [])
  obtain ⟨he89, hedge_len, hok9, hedge_sem⟩ := foldl_range_spec stepEdge
    (fun j π => ∃ a < q, ∃ b < q, adj a b = true ∧ (π (j + 1)).1 = a ∧ (π (j + 2)).1 = b)
    n8 (m - 1) hok8 fun nds idxs j hj hext hok => by
      have hbase := he08.trans hext
      obtain ⟨he1, hok1', hpair_ok, hpair_sat⟩ := foldl_pushPair_spec
        (fun (_ : ℕ × ℕ) => j + 1) (fun _ => j + 2) Prod.fst Prod.snd
        nds hbase hok edgePairs fun p hp => by
          obtain ⟨h1, h2, _⟩ := (hedgePairs_mem p).mp hp; omega
      obtain ⟨he2, hok2', hr_p, hr_sat⟩ :=
        pushChain_or_spec (hbase.trans he1) hok1' _ hpair_ok
      refine ⟨(pushChain _ StarDAGNode.pathOr 5 _).1,
        (pushChain _ StarDAGNode.pathOr 5 _).2, rfl, he1.trans he2, hok2', hr_p, fun π => ?_⟩
      rw [hr_sat π, hpair_sat π]
      constructor
      · rintro ⟨⟨a, b⟩, hab, h1, h2⟩
        obtain ⟨ha, hb, hadj⟩ := (hedgePairs_mem (a, b)).mp hab
        exact ⟨a, ha, b, hb, hadj, h1, h2⟩
      · rintro ⟨a, ha, b, hb, hadj, h1, h2⟩
        exact ⟨(a, b), (hedgePairs_mem (a, b)).mpr ⟨ha, hb, hadj⟩, h1, h2⟩
  change p9.2.length = m - 1 at hedge_len
  have he09 : IsExt (hardBaseNodes q m) p9.1 := he08.trans he89
  have hedge_in9 : ∀ x ∈ p9.2, PathIdx p9.1 x := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [← List.getD_eq_getElem _ 0 hj]; exact (hedge_sem j (by omega)).1
  let p10 := pushChain p9.1 StarDAGNode.pathAnd 4 p9.2
  obtain ⟨he910, hok10, hallEdge_p, hallEdge_sat'⟩ := pushChain_and_spec he09 hok9 p9.2 hedge_in9
  have he810 : IsExt n8 p10.1 := he89.trans he910
  have he010 : IsExt (hardBaseNodes q m) p10.1 := he09.trans he910
  have hallEdge_sat : ∀ π, (PCTLStarDAG.unfoldPath p10.1 p10.2).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∀ j < m - 1, ∃ a < q, ∃ b < q, adj a b = true ∧
        (π (j + 1)).1 = a ∧ (π (j + 2)).1 = b := fun π => by
    rw [hallEdge_sat' π]
    constructor
    · intro h j hj
      have hj' : j < p9.2.length := by omega
      have hm1 := h _ (List.getElem_mem hj')
      rw [← List.getD_eq_getElem _ 0 hj'] at hm1
      exact (hedge_sem j hj).2 π |>.mp hm1
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ 0 hj]
      exact (hedge_sem j (by omega)).2 π |>.mpr (h j (by omega))
  obtain ⟨he1013, hok13, hc4_13, hsat_c4'⟩ := pushAlwaysGuard_spec he010 hok10 (he810.pathIdx hnh8)
    hallEdge_p (fun π => by rw [he810.unfoldPath hnh8.1]; exact hsat_nh π) hallEdge_sat
  refine ⟨he810.trans he1013, hok13, hc4_13, fun (π : ℕ → Fin (q + 2)) => ?_⟩
  rw [hsat_c4' π]
  simp [DTMC.suffixPath_apply, Nat.add_assoc]

private theorem hardStage5_spec (q m : ℕ) (n13 : List StarDAGNode) (idxNotHash : ℕ)
    (he013 : IsExt (hardBaseNodes q m) n13) (hok13 : PrefixOK (q + 2) n13)
    (hnh13 : PathIdx n13 idxNotHash)
    (hsat_nh : ∀ π, (PCTLStarDAG.unfoldPath n13 idxNotHash).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔ (π 0).1 ≠ q) :
    let r := hardStage5 q m n13 idxNotHash
    let B := m + 1
    IsExt n13 r.1 ∧ PrefixOK (q + 2) r.1 ∧ PathIdx r.1 r.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath r.1 r.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨ (π (u + B + 1)).1 = q + 1 ∨
        ∃ i < m, ∀ j < m, j ≠ i →
          (π (u + j + 1)).1 < q ∧ (π (u + j + 1)).1 = (π (u + B + j + 1)).1 := by
  dsimp only
  rw [hardStage5_eq]
  dsimp only
  let B := m + 1
  let stepSame : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc j =>
    let q1 := (List.range q).foldl (fun (acc2 : List StarDAGNode × List ℕ) a =>
      let r := pushNode acc2.1
        (.pathAnd (hardIdxAt q (j + 1) a) (hardIdxAt q (B + j + 1) a))
      (r.1, acc2.2 ++ [r.2])) (acc.1, [])
    let q2 := pushChain q1.1 StarDAGNode.pathOr 5 q1.2
    (q2.1, acc.2 ++ [q2.2])
  let p14 := (List.range m).foldl stepSame (n13, [])
  obtain ⟨he1314, hsame_len, hok14, hsame_sem⟩ := foldl_range_spec stepSame
    (fun j π => (π (j + 1)).1 < q ∧ (π (j + 1)).1 = (π (B + j + 1)).1)
    n13 m hok13 fun nds idxs j hj hext hok => by
      have hbase := he013.trans hext
      obtain ⟨he1, hok1', ha_ok, ha_sat⟩ := foldl_pushPair_spec
        (fun (_ : ℕ) => j + 1) (fun _ => B + j + 1) (fun a => a) (fun a => a)
        nds hbase hok (List.range q) fun a ha => by
          have := List.mem_range.mp ha; omega
      obtain ⟨he2, hok2', hr_p, hr_sat⟩ :=
        pushChain_or_spec (hbase.trans he1) hok1' _ ha_ok
      refine ⟨(pushChain _ StarDAGNode.pathOr 5 _).1,
        (pushChain _ StarDAGNode.pathOr 5 _).2, rfl, he1.trans he2, hok2', hr_p, fun π => ?_⟩
      rw [hr_sat π, ha_sat π]
      constructor
      · rintro ⟨a, ha, h1, h2⟩
        exact ⟨by have := List.mem_range.mp ha; omega, h1.trans h2.symm⟩
      · rintro ⟨hlt, heq⟩
        exact ⟨(π (j + 1)).1, List.mem_range.mpr hlt, rfl, heq.symm⟩
  change p14.2.length = m at hsame_len
  have he014 : IsExt (hardBaseNodes q m) p14.1 := he013.trans he1314
  let stepOff : List StarDAGNode × List ℕ → ℕ → List StarDAGNode × List ℕ := fun acc i =>
    let others := ((List.range m).filter fun j => decide (j ≠ i)).map fun j => p14.2.getD j 4
    let r := pushChain acc.1 StarDAGNode.pathAnd 4 others
    (r.1, acc.2 ++ [r.2])
  let p15 := (List.range m).foldl stepOff (p14.1, [])
  obtain ⟨he1415, hoff_len, hok15, hoff_sem⟩ := foldl_range_spec stepOff
    (fun i π => ∀ j < m, j ≠ i → (π (j + 1)).1 < q ∧ (π (j + 1)).1 = (π (B + j + 1)).1)
    p14.1 m hok14 fun nds idxs i _ hext hok => by
      have hbase := he014.trans hext
      let others := ((List.range m).filter fun j => decide (j ≠ i)).map fun j => p14.2.getD j 4
      have hoth_ok : ∀ x ∈ others, PathIdx nds x := by
        intro x hx
        simp only [others, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
        obtain ⟨j, ⟨hjm, _⟩, rfl⟩ := hx
        have hdj : p14.2.getD j 4 = p14.2.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [hdj]; exact hext.pathIdx (hsame_sem j hjm).1
      obtain ⟨he', hok', hr_p, hr_sat⟩ := pushChain_and_spec hbase hok others hoth_ok
      refine ⟨(pushChain nds StarDAGNode.pathAnd 4 others).1,
        (pushChain nds StarDAGNode.pathAnd 4 others).2, rfl, he', hok', hr_p, fun π => ?_⟩
      rw [hr_sat π]
      simp only [others, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · intro h j hjm hji
        have hsat_j := h _ ⟨j, ⟨hjm, hji⟩, rfl⟩
        have hdj : p14.2.getD j 4 = p14.2.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [hdj, hext.unfoldPath (hsame_sem j hjm).1.1] at hsat_j
        exact (hsame_sem j hjm).2 π |>.mp hsat_j
      · rintro h _ ⟨j, ⟨hjm, hji⟩, rfl⟩
        have hdj : p14.2.getD j 4 = p14.2.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [hdj, hext.unfoldPath (hsame_sem j hjm).1.1]
        exact (hsame_sem j hjm).2 π |>.mpr (h j hjm hji)
  change p15.2.length = m at hoff_len
  have he015 : IsExt (hardBaseNodes q m) p15.1 := he014.trans he1415
  have hoff_in15 : ∀ x ∈ p15.2, PathIdx p15.1 x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [← List.getD_eq_getElem _ 0 hi]; exact (hoff_sem i (by omega)).1
  let p16 := pushChain p15.1 StarDAGNode.pathOr 5 p15.2
  obtain ⟨he1516, hok16, hsomeOff_p, hsomeOff_sat'⟩ := pushChain_or_spec he015 hok15 p15.2 hoff_in15
  have he016 : IsExt (hardBaseNodes q m) p16.1 := he015.trans he1516
  have hsomeOff_sat : ∀ π, (PCTLStarDAG.unfoldPath p16.1 p16.2).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∃ i < m, ∀ j < m, j ≠ i → (π (j + 1)).1 < q ∧ (π (j + 1)).1 = (π (B + j + 1)).1 :=
    fun π => by
      rw [hsomeOff_sat' π]
      constructor
      · rintro ⟨x, hx, hsat⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [← List.getD_eq_getElem _ 0 hi] at hsat
        exact ⟨i, by omega, (hoff_sem i (by omega)).2 π |>.mp hsat⟩
      · rintro ⟨i, hi, hall⟩
        have hi' : i < p15.2.length := by omega
        refine ⟨p15.2[i]'hi', List.getElem_mem hi', ?_⟩
        rw [← List.getD_eq_getElem _ 0 hi']
        exact (hoff_sem i hi).2 π |>.mpr hall
  have hdB1_16 := he016.pathIdx (hardBaseNodes_pathIdx_at q m (B + 1) (q + 1) (by omega) (by omega))
  let p17 := pushNode p16.1 (.pathOr (hardIdxAt q (B + 1) (q + 1)) p16.2)
  have he1617 : IsExt p16.1 p17.1 := IsExt.pushNode _ _
  have he017 : IsExt (hardBaseNodes q m) p17.1 := he016.trans he1617
  have he1317 : IsExt n13 p17.1 := ((he1314.trans he1415).trans he1516).trans he1617
  have hok17 : PrefixOK (q + 2) p17.1 :=
    prefixOK_pushNode hok16 ⟨hdB1_16.1, hsomeOff_p.1, hdB1_16.2, hsomeOff_p.2⟩ trivial
  have hi17 : PathIdx p17.1 p17.2 := pathIdx_pushNode _ _ rfl
  have hsat_17 : ∀ π, (PCTLStarDAG.unfoldPath p17.1 p17.2).Sat
      ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      (π (B + 1)).1 = q + 1 ∨
        ∃ i < m, ∀ j < m, j ≠ i → (π (j + 1)).1 < q ∧ (π (j + 1)).1 = (π (B + j + 1)).1 :=
    fun π => by
      rw [sat_pushNode_or _ p16.1 hdB1_16.1 hsomeOff_p.1 π,
        sat_ext_at he016 (by omega) (by omega) π, hsomeOff_sat π]
  obtain ⟨he1720, hok20, hc5_20, hsat_c5'⟩ :=
    pushAlwaysGuard_spec he017 hok17 (he1317.pathIdx hnh13)
      hi17 (fun π => by rw [he1317.unfoldPath hnh13.1]; exact hsat_nh π) hsat_17
  refine ⟨he1317.trans he1720, hok20, hc5_20, fun (π : ℕ → Fin (q + 2)) => ?_⟩
  rw [hsat_c5' π]
  simp [B, DTMC.suffixPath_apply, Nat.add_assoc]

private theorem hardStage6_spec (q m : ℕ) (tN : List ℕ) (n20 : List StarDAGNode)
    (htN_lt : ∀ j < m, tN.getD j 0 < q)
    (he020 : IsExt (hardBaseNodes q m) n20) (hok20 : PrefixOK (q + 2) n20) :
    let r := hardStage6 q m tN n20
    let B := m + 1
    IsExt n20 r.1 ∧ PrefixOK (q + 2) r.1 ∧ PathIdx r.1 r.2 ∧
    ∀ π, (PCTLStarDAG.unfoldPath r.1 r.2).Sat
        ((hardDTMC q).toNatDTMC (hardDTMC_valid q)) π ↔
      ∃ u, (π u).1 = q ∧ (π (u + B)).1 = q ∧ (π (u + B + 1)).1 = q + 1 ∧
        ∀ j < m, (π (u + j + 1)).1 = tN.getD j 0 := by
  dsimp only
  rw [hardStage6_eq]
  dsimp only
  let B := m + 1
  let targetList := [hardIdxAt q 0 q, hardIdxAt q B q, hardIdxAt q (B + 1) (q + 1)] ++
    (List.range m).map fun j => hardIdxAt q (j + 1) (tN.getD j 0)
  have htarg_ok : ∀ x ∈ targetList, PathIdx n20 x := by
    intro x hx
    simp only [targetList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
    · exact he020.pathIdx (hardBaseNodes_pathIdx_at q m 0 q (by omega) (by omega))
    · exact he020.pathIdx (hardBaseNodes_pathIdx_at q m B q (by omega) (by omega))
    · exact he020.pathIdx (hardBaseNodes_pathIdx_at q m (B + 1) (q + 1) (by omega) (by omega))
    · exact he020.pathIdx
        (hardBaseNodes_pathIdx_at q m (j + 1) _ (by omega) (by have := htN_lt j hj; omega))
  let p21 := pushChain n20 StarDAGNode.pathAnd 4 targetList
  obtain ⟨he2021, hok21, htarg_p, htarg_sat'⟩ := pushChain_and_spec he020 hok20 targetList htarg_ok
  have he2122 : IsExt p21.1 (pushNode p21.1 (.pathEventually p21.2)).1 := IsExt.pushNode _ _
  have hok22 : PrefixOK (q + 2) (pushNode p21.1 (.pathEventually p21.2)).1 :=
    prefixOK_pushNode hok21 htarg_p trivial
  have hc6_22 : PathIdx (pushNode p21.1 (.pathEventually p21.2)).1
      (pushNode p21.1 (.pathEventually p21.2)).2 := pathIdx_pushNode _ _ rfl
  refine ⟨he2021.trans he2122, hok22, hc6_22, fun π => ?_⟩
  rw [sat_pushNode_eventually _ p21.1 htarg_p.1 π]
  refine exists_congr fun u => ?_
  set π' := DTMC.suffixPath π u
  have hsp : ∀ k, (π' k).1 = (π (u + k)).1 :=
    fun k => congrArg Fin.val (DTMC.suffixPath_apply π u k)
  rw [htarg_sat' π']
  simp only [targetList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
    · simpa [hsp] using
        (sat_ext_at he020 (by omega) (by omega) π').mp (h _ (Or.inl (Or.inl rfl)))
    · simpa [hsp] using
        (sat_ext_at he020 (by omega) (by omega) π').mp (h _ (Or.inl (Or.inr (Or.inl rfl))))
    · simpa [hsp, Nat.add_assoc] using
        (sat_ext_at he020 (by omega) (by omega) π').mp (h _ (Or.inl (Or.inr (Or.inr rfl))))
    · simpa [hsp, Nat.add_assoc] using
        (sat_ext_at he020 (by omega) (by have := htN_lt j hj; omega) π').mp
          (h _ (Or.inr ⟨j, hj, rfl⟩))
  · rintro ⟨h0, hB, hB1, hj⟩ x hx
    rcases hx with (rfl | rfl | rfl) | ⟨j, hjm, rfl⟩
    · exact (sat_ext_at he020 (by omega) (by omega) π').mpr
        (by simpa [hsp] using h0)
    · exact (sat_ext_at he020 (by omega) (by omega) π').mpr
        (by simpa [hsp] using hB)
    · exact (sat_ext_at he020 (by omega) (by omega) π').mpr
        (by simpa [hsp, Nat.add_assoc] using hB1)
    · exact (sat_ext_at he020 (by omega) (by have := htN_lt j hjm; omega) π').mpr
        (by simpa [hsp, Nat.add_assoc] using hj j hjm)

/-- Validity, implication-freeness, and six-clause valid-path characterization of
`hardDAGNonempty`. -/
theorem hardDAGNonempty_path_iff (q : ℕ) (adj : ℕ → ℕ → Bool)
    (sN tN : List ℕ) (_hm : 0 < sN.length) (_hlen : sN.length = tN.length)
    (hsN_lt : ∀ j < sN.length, sN.getD j 0 < q)
    (htN_lt : ∀ j < sN.length, tN.getD j 0 < q) :
    let m := sN.length
    let B := m + 1
    let D := hardDAGNonempty q adj sN tN
    let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
    D.Valid (q + 2) ∧ D.toFormula.ImplicationFree ∧
    (D.toFormula.Sat M (⟨q, by omega⟩ : Fin (q + 2)) ↔
      ∃ π ∈ M.ValidPaths (⟨q, by omega⟩ : Fin (q + 2)),
        (∃ T, (π T).1 = q + 1) ∧
        ((π 0).1 = q ∧ (π B).1 = q ∧ ∀ j < m, (π (j + 1)).1 = sN.getD j 0) ∧
        (∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨
          ((π (u + B)).1 = q ∧ ∀ j < m, (π (u + j + 1)).1 < q)) ∧
        (∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨
          ∀ j < m - 1, ∃ a < q, ∃ b < q, adj a b = true ∧
            (π (u + j + 1)).1 = a ∧ (π (u + j + 2)).1 = b) ∧
        (∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨ (π (u + B + 1)).1 = q + 1 ∨
          ∃ i < m, ∀ j < m, j ≠ i →
            (π (u + j + 1)).1 < q ∧ (π (u + j + 1)).1 = (π (u + B + j + 1)).1) ∧
        (∃ u, (π u).1 = q ∧ (π (u + B)).1 = q ∧ (π (u + B + 1)).1 = q + 1 ∧
          ∀ j < m, (π (u + j + 1)).1 = tN.getD j 0)) := by
  let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
  let m := sN.length
  let B := m + 1
  let r12 := hardStage12 q sN
  obtain ⟨he012, hok12, hnh12, hc1_12, hc2_12, hsat_nh12, hsat_c1, hsat_c2⟩ :=
    hardStage12_spec q sN hsN_lt
  let r3 := hardStage3 q m r12.1 r12.2.1
  obtain ⟨he123, hok3, hc3_3, hsat_c3⟩ :=
    hardStage3_spec q m r12.1 r12.2.1 he012 hok12 hnh12 hsat_nh12
  have he03 : IsExt (hardBaseNodes q m) r3.1 := he012.trans he123
  let r4 := hardStage4 q m adj r3.1 r12.2.1
  obtain ⟨he34, hok4, hc4_4, hsat_c4⟩ :=
    hardStage4_spec q m adj r3.1 r12.2.1 he03 hok3 (he123.pathIdx hnh12)
      (fun π => by rw [he123.unfoldPath hnh12.1]; exact hsat_nh12 π)
  have he04 : IsExt (hardBaseNodes q m) r4.1 := he03.trans he34
  have he124 : IsExt r12.1 r4.1 := he123.trans he34
  let r5 := hardStage5 q m r4.1 r12.2.1
  obtain ⟨he45, hok5, hc5_5, hsat_c5⟩ :=
    hardStage5_spec q m r4.1 r12.2.1 he04 hok4 (he124.pathIdx hnh12)
      (fun π => by rw [he124.unfoldPath hnh12.1]; exact hsat_nh12 π)
  have he05 : IsExt (hardBaseNodes q m) r5.1 := he04.trans he45
  let r6 := hardStage6 q m tN r5.1
  obtain ⟨he56, hok6, hc6_6, hsat_c6⟩ := hardStage6_spec q m tN r5.1 htN_lt he05 hok5
  have he06 : IsExt (hardBaseNodes q m) r6.1 := he05.trans he56
  have he46 : IsExt r4.1 r6.1 := he45.trans he56
  have he36 : IsExt r3.1 r6.1 := he34.trans he46
  have he126 : IsExt r12.1 r6.1 := he123.trans he36
  let cs := [r12.2.2.1, r12.2.2.2, r3.2, r4.2, r5.2, r6.2]
  have hcs_ok : ∀ x ∈ cs, PathIdx r6.1 x := by
    intro x hx
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact he126.pathIdx hc1_12
    · exact he126.pathIdx hc2_12
    · exact he36.pathIdx hc3_3
    · exact he46.pathIdx hc4_4
    · exact he56.pathIdx hc5_5
    · exact hc6_6
  let p23 := pushChain r6.1 StarDAGNode.pathAnd 4 cs
  obtain ⟨_, hok23, hphi_p, hsat_phi'⟩ := pushChain_and_spec he06 hok6 cs hcs_ok
  let p24 := pushNode p23.1 (.stateProb .gt 0 p23.2)
  have hok24 : PrefixOK (q + 2) p24.1 :=
    prefixOK_pushNode hok23 ⟨le_rfl, by norm_num, hphi_p.1, hphi_p.2⟩ trivial
  have hD_eq : hardDAGNonempty q adj sN tN = ⟨p24.1, p24.2⟩ := rfl
  have hD_valid : (hardDAGNonempty q adj sN tN).Valid (q + 2) := by
    rw [hD_eq]
    refine ⟨by simp [p24, pushNode], ?_, hok24.1⟩
    simp only [p24, pushNode]
    rw [getD_append_singleton_length]
    rfl
  have hD_imp : (hardDAGNonempty q adj sN tN).toFormula.ImplicationFree := by
    rw [hD_eq, PCTLStarDAG.toFormula_eq_unfoldState]
    exact (unfold_impFree_of_all hok24.2 p24.2).1
  have hsat_phi : ∀ π, (PCTLStarDAG.unfoldPath p23.1 p23.2).Sat M π ↔
      (∃ T, (π T).1 = q + 1) ∧
      ((π 0).1 = q ∧ (π B).1 = q ∧ ∀ j < m, (π (j + 1)).1 = sN.getD j 0) ∧
      (∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨
        ((π (u + B)).1 = q ∧ ∀ j < m, (π (u + j + 1)).1 < q)) ∧
      (∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨
        ∀ j < m - 1, ∃ a < q, ∃ b < q, adj a b = true ∧
          (π (u + j + 1)).1 = a ∧ (π (u + j + 2)).1 = b) ∧
      (∀ u, (π u).1 = q → (π (u + 1)).1 = q + 1 ∨ (π (u + B + 1)).1 = q + 1 ∨
        ∃ i < m, ∀ j < m, j ≠ i →
          (π (u + j + 1)).1 < q ∧ (π (u + j + 1)).1 = (π (u + B + j + 1)).1) ∧
      (∃ u, (π u).1 = q ∧ (π (u + B)).1 = q ∧ (π (u + B + 1)).1 = q + 1 ∧
        ∀ j < m, (π (u + j + 1)).1 = tN.getD j 0) := fun π => by
    rw [hsat_phi' π]
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [he126.unfoldPath hc1_12.1, hsat_c1 π, he126.unfoldPath hc2_12.1, hsat_c2 π,
      he36.unfoldPath hc3_3.1, hsat_c3 π, he46.unfoldPath hc4_4.1, hsat_c4 π,
      he56.unfoldPath hc5_5.1, hsat_c5 π, hsat_c6 π]
  refine ⟨hD_valid, hD_imp, ?_⟩
  change (PCTLStarDAG.unfoldState (pushNode p23.1 (.stateProb .gt 0 p23.2)).1
    (pushNode p23.1 (.stateProb .gt 0 p23.2)).2).Sat M ⟨q, by simp⟩ ↔ _
  rw [sat_pushNode_probGt0 M p23.1 hphi_p.1 ⟨q, by simp⟩]
  have hpos := hardDTMC_prob_pos_iff q (PCTLStarDAG.unfoldPath p23.1 p23.2)
    (fun π hsat => by obtain ⟨T, hT⟩ := ((hsat_phi π).mp hsat).1; exact ⟨T, Fin.ext hT⟩)
  exact hpos.trans (exists_congr fun π => and_congr_right fun _ => hsat_phi π)

end Papers.arxiv_2306_05806
