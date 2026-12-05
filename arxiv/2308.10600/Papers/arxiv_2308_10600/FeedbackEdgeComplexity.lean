module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.FeedbackEdgeAlg
public import Papers.arxiv_2308_10600.FeedbackEdgeKernel

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feedback-Edge Kernel Correctness, `FPT`, and Corollary 1 (`main.tex:567`)

Establishes full mathematical soundness of the polynomial-time feedback-edge kernelization
`feKernel` from `FeedbackEdgeAlg`, connecting its traced maximal paths to `ForestPathDecomp`,
repaired Lemma 3 (`fenCutoff`, `fenShortEdgeSum_le`), and Theorem 2 (`hasBRACDrawing_of_fenShort`,
`fen_kernel_size_arith`), and derives `IsKernelization`, `HasKernel`, `BRAC ∈ FPT encBRAC feParam`,
and **Corollary 1** (`main.tex:567`).

## Main definitions

* `feKernelSizeBound`: explicit size bound `100 * ((36 * k) ^ (4 * k) + 1) ^ 2` for `feKernel`.

## Main results

* `feKernel_mem_iff`: exact `BRAC` decision equivalence `feKernel inst ∈ BRAC ↔ inst ∈ BRAC`.
* `numEdges_feKernel_le`: `numEdges (feKernel inst) ≤ (36 * feParam inst) ^ (4 * feParam inst)`.
* `feKernel_isKernelization`, `brac_hasKernel_fe`, `brac_mem_FPT_fe`: `IsKernelization`,
  `HasKernel`, and `FPT` membership parameterized by `feParam`.
* `brac_decidableInTimeO_fe` (**Corollary 1**, `main.tex:567`): `2 ^ (fe ^ O(fe)) + poly(|enc|)`
  deterministic multi-tape Turing-machine time bound.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 1. Exact Correspondence Between Path Tracing and `ForestPathDecomp` -/

private theorem edgeListAdj_eq_true_iff (n : ℕ) (E : List (ℕ × ℕ)) (u v : Fin n) (hne : u ≠ v) :
    edgeListAdj E u.val v.val = true ↔ (canonGraph n E).Adj u v := by
  rw [canonGraph_adj_iff, edgeListAdj_eq_true_iff_mem]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨_, h | h⟩
    · exact ⟨(u.val, v.val), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v.val, u.val), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem mem_edgeListNbrs_iff (n : ℕ) (E : List (ℕ × ℕ)) (u : Fin n) (v : ℕ) :
    v ∈ edgeListNbrs n E u.val ↔ ∃ hv : v < n, (canonGraph n E).Adj u ⟨v, hv⟩ := by
  rw [mem_edgeListNbrs_iff_adj]
  constructor
  · rintro ⟨hv, hne, hadj⟩
    refine ⟨hv, (edgeListAdj_eq_true_iff n E u ⟨v, hv⟩ fun h => hne (congrArg Fin.val h)).mp hadj⟩
  · rintro ⟨hv, hadj⟩
    have hne : u.val ≠ v := fun h => hadj.ne (Fin.ext h)
    exact ⟨hv, hne, (edgeListAdj_eq_true_iff n E u ⟨v, hv⟩ hadj.ne).mpr hadj⟩

private theorem length_edgeListNbrs_eq_degree (n : ℕ) (E : List (ℕ × ℕ))
    [DecidableRel (canonGraph n E).Adj] (u : Fin n) :
    (edgeListNbrs n E u.val).length = (canonGraph n E).degree u := by
  have hnd : (edgeListNbrs n E u.val).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd, SimpleGraph.degree]
  refine Finset.card_bij
    (fun v hv => ⟨v, ((mem_edgeListNbrs_iff n E u v).mp (List.mem_toFinset.mp hv)).1⟩)
    (fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((mem_edgeListNbrs_iff n E u v).mp (List.mem_toFinset.mp hv)).2)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun w hw => ⟨w.val, List.mem_toFinset.mpr ((mem_edgeListNbrs_iff n E u w.val).mpr
      ⟨w.isLt, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩), Fin.eta w w.isLt⟩)

private theorem tracePath_eq_rev_seq {n : ℕ} {T F : List (ℕ × ℕ)}
    [DecidableRel (canonGraph n T).Adj]
    {S : Finset (Fin n)}
    (hsp : ∀ u : Fin n, isSpecialVert n T F u.val = true ↔ u ∈ S)
    (hdeg2 : ∀ v : Fin n, v ∉ S → (canonGraph n T).degree v = 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (vseq : Fin (m + 1) → Fin n)
    (hend : vseq (Fin.last m) ∈ S)
    (hint : ∀ k : Fin (m + 1), 0 < k.val → k.val < m → vseq k ∉ S)
    (hadj : ∀ k : Fin m, (canonGraph n T).Adj (vseq k.castSucc) (vseq k.succ))
    (hback : ∀ k : ℕ, (hk : k + 2 ≤ m) →
      vseq ⟨k, by omega⟩ ≠ vseq ⟨k + 2, by omega⟩) :
    tracePath n T F (vseq 0).val (vseq ⟨1, by omega⟩).val =
      (List.range (m + 1)).reverse.map fun j =>
        if h : j ≤ m then (vseq ⟨j, Nat.lt_succ_of_le h⟩).val else 0 := by
  let revSeq : ℕ → List ℕ := fun k =>
    (List.range (k + 1)).reverse.map fun j =>
      if h : j ≤ m then (vseq ⟨j, Nat.lt_succ_of_le h⟩).val else 0
  have hrev_succ : ∀ k, (hk : k + 1 ≤ m) →
      revSeq (k + 1) = (vseq ⟨k + 1, by omega⟩).val :: revSeq k := fun k hk => by
    dsimp only [revSeq]
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons]
    simp only [hk, ↓reduceDIte]
  have hiter : ∀ k : ℕ,
      let st := (List.range k).foldl (fun st _ => traceStep n T F st)
        ((vseq 0).val, ((vseq ⟨1, by omega⟩).val, [(vseq ⟨1, by omega⟩).val, (vseq 0).val]))
      if hk : k + 1 ≤ m then
        st = ((vseq ⟨k, by omega⟩).val, ((vseq ⟨k + 1, by omega⟩).val, revSeq (k + 1)))
      else
        st = ((vseq ⟨m - 1, by omega⟩).val, ((vseq (Fin.last m)).val, revSeq m)) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_add, hm1, ↓reduceDIte]
      have h1 : revSeq 1 = [(vseq ⟨1, by omega⟩).val, (vseq 0).val] := by
        rw [hrev_succ 0 hm1]
        dsimp only [revSeq]
        simp [List.range_one]
      exact Prod.ext (congrArg (fun j => (vseq j).val) (Fin.ext (by simp))) (by rw [h1])
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hkm : k + 1 < m
      · have hk1 : k + 1 ≤ m := by omega
        have hk2 : k + 2 ≤ m := by omega
        simp only [hk1, ↓reduceDIte] at ih
        simp only [hk2, ↓reduceDIte]
        rw [ih]
        have hcur_not_S : vseq ⟨k + 1, by omega⟩ ∉ S :=
          hint ⟨k + 1, by omega⟩ (by simp) hkm
        have hsp_f : isSpecialVert n T F (vseq ⟨k + 1, by omega⟩).val = false :=
          Bool.eq_false_iff.mpr fun h => hcur_not_S ((hsp _).mp h)
        rw [traceStep_of_not_special hsp_f]
        dsimp only
        set cur : Fin n := vseq ⟨k + 1, by omega⟩
        set prev : Fin n := vseq ⟨k, by omega⟩
        set nxt : Fin n := vseq ⟨k + 2, by omega⟩
        have hprev_mem : prev.val ∈ edgeListNbrs n T cur.val :=
          (mem_edgeListNbrs_iff n T cur prev.val).mpr ⟨prev.isLt, (hadj ⟨k, by omega⟩).symm⟩
        have hnxt_mem : nxt.val ∈ edgeListNbrs n T cur.val :=
          (mem_edgeListNbrs_iff n T cur nxt.val).mpr ⟨nxt.isLt, hadj ⟨k + 1, by omega⟩⟩
        have hprev_ne_nxt : prev.val ≠ nxt.val := fun h => hback k hk2 (Fin.ext h)
        have hlen2 : (edgeListNbrs n T cur.val).length = 2 := by
          rw [length_edgeListNbrs_eq_degree, hdeg2 cur hcur_not_S]
        have hnd : (edgeListNbrs n T cur.val).Nodup := List.nodup_range.filter _
        have hfilt_eq :
            ((edgeListNbrs n T cur.val).filter fun x => decide (x ≠ prev.val)) = [nxt.val] := by
          cases hL : edgeListNbrs n T cur.val with
          | nil => rw [hL] at hlen2; simp at hlen2
          | cons a tl =>
            cases tl with
            | nil => rw [hL] at hlen2; simp at hlen2
            | cons b tl2 =>
              cases tl2 with
              | cons c tl3 => rw [hL] at hlen2; simp at hlen2
              | nil =>
                rw [hL] at hprev_mem hnxt_mem hnd
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hprev_mem hnxt_mem
                rcases hprev_mem with hp | hp <;> rcases hnxt_mem with hn' | hn'
                · exact absurd (hp.trans hn'.symm) hprev_ne_nxt
                · rw [← hp, ← hn']; simp [hprev_ne_nxt.symm]
                · rw [← hp, ← hn']; simp [hprev_ne_nxt.symm]
                · exact absurd (hp.trans hn'.symm) hprev_ne_nxt
        rw [hfilt_eq]
        simp only [List.getD_cons_zero]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [hrev_succ (k + 1) hk2]
      · have hnot2 : ¬ (k + 1 + 1 ≤ m) := by omega
        simp only [hnot2, ↓reduceDIte]
        by_cases hk1 : k + 1 ≤ m
        · have hkeq : k + 1 = m := by omega
          have hkm1 : k = m - 1 := by omega
          simp only [hk1, ↓reduceDIte] at ih
          rw [ih]
          have hv_eq : vseq ⟨k + 1, by omega⟩ = vseq (Fin.last m) :=
            congrArg vseq (Fin.ext hkeq)
          have hsp_t : isSpecialVert n T F (vseq ⟨k + 1, by omega⟩).val = true :=
            (hsp _).mpr (hv_eq ▸ hend)
          rw [traceStep_of_special hsp_t]
          refine Prod.ext (congrArg (fun j => (vseq j).val) (Fin.ext hkm1))
            (Prod.ext (congrArg Fin.val hv_eq) (congrArg revSeq hkeq))
        · simp only [hk1, ↓reduceDIte] at ih
          rw [ih]
          have hsp_t : isSpecialVert n T F (vseq (Fin.last m)).val = true := (hsp _).mpr hend
          rw [traceStep_of_special hsp_t]
  rw [tracePath_eq_foldl]
  have hspec := hiter n
  have hnot : ¬ (n + 1 ≤ m) := by omega
  simp only [hnot, ↓reduceDIte] at hspec
  exact congrArg (fun p => p.2.2) hspec

private theorem decomp_len_lt {n : ℕ} {T : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (D₀ : ForestPathDecomp T S) (i : Fin D₀.numPaths) : D₀.len i < n := by
  have hinj : Function.Injective (D₀.verts i) := by
    intro k₁ k₂ heq
    by_cases h10 : k₁.val = 0
    · by_cases h20 : k₂.val = 0
      · exact Fin.ext (by omega)
      · by_cases h2l : k₂.val = D₀.len i
        · exfalso
          exact D₀.start_ne_end i
            (by rw [show (0 : Fin _) = k₁ from Fin.ext h10.symm,
              show Fin.last (D₀.len i) = k₂ from Fin.ext h2l.symm]; exact heq)
        · exfalso
          exact D₀.interior_not_mem i k₂ (by omega) (by omega)
            (heq ▸ (show k₁ = 0 from Fin.ext h10) ▸ D₀.start_mem i)
    · by_cases h1l : k₁.val = D₀.len i
      · by_cases h20 : k₂.val = 0
        · exfalso
          exact D₀.start_ne_end i
            (by rw [show (0 : Fin _) = k₂ from Fin.ext h20.symm,
              show Fin.last (D₀.len i) = k₁ from Fin.ext h1l.symm]; exact heq.symm)
        · by_cases h2l : k₂.val = D₀.len i
          · exact Fin.ext (by omega)
          · exfalso
            exact D₀.interior_not_mem i k₂ (by omega) (by omega)
              (heq ▸ (show k₁ = Fin.last (D₀.len i) from Fin.ext h1l) ▸ D₀.end_mem i)
      · by_cases h20 : k₂.val = 0
        · exfalso
          exact D₀.interior_not_mem i k₁ (by omega) (by omega)
            (heq.symm ▸ (show k₂ = 0 from Fin.ext h20) ▸ D₀.start_mem i)
        · by_cases h2l : k₂.val = D₀.len i
          · exfalso
            exact D₀.interior_not_mem i k₁ (by omega) (by omega)
              (heq.symm ▸ (show k₂ = Fin.last (D₀.len i) from Fin.ext h2l) ▸ D₀.end_mem i)
          · exact Fin.ext
              (D₀.interior_inj i i k₁ k₂ (by omega) (by omega) (by omega) (by omega) heq).2
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

private theorem decomp_no_backtrack {n : ℕ} {T : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (D₀ : ForestPathDecomp T S) (i : Fin D₀.numPaths) (r : ℕ) (hr : r + 2 ≤ D₀.len i) :
    D₀.verts i ⟨r, by omega⟩ ≠ D₀.verts i ⟨r + 2, by omega⟩ := by
  intro hEq
  have heq_e :
      s(D₀.verts i (⟨r, by omega⟩ : Fin (D₀.len i)).castSucc,
        D₀.verts i (⟨r, by omega⟩ : Fin (D₀.len i)).succ) =
      s(D₀.verts i (⟨r + 1, by omega⟩ : Fin (D₀.len i)).castSucc,
        D₀.verts i (⟨r + 1, by omega⟩ : Fin (D₀.len i)).succ) := by
    rw [Sym2.eq_iff]; right; exact ⟨hEq, rfl⟩
  have := (D₀.edge_inj i i ⟨r, by omega⟩ ⟨r + 1, by omega⟩ heq_e).2
  simp at this

private theorem tracePath_decomp_fwd {n : ℕ} {T F : List (ℕ × ℕ)}
    [DecidableRel (canonGraph n T).Adj]
    {S : Finset (Fin n)}
    (hsp : ∀ u : Fin n, isSpecialVert n T F u.val = true ↔ u ∈ S)
    (hdeg2 : ∀ v : Fin n, v ∉ S → (canonGraph n T).degree v = 2)
    (D₀ : ForestPathDecomp (canonGraph n T) S) (i : Fin D₀.numPaths) :
    tracePath n T F (D₀.verts i 0).val
        (D₀.verts i ⟨1, by have := D₀.len_pos i; omega⟩).val =
      (List.range (D₀.len i + 1)).reverse.map fun j =>
        if h : j ≤ D₀.len i then (D₀.verts i ⟨j, Nat.lt_succ_of_le h⟩).val else 0 :=
  tracePath_eq_rev_seq hsp hdeg2 (D₀.len_pos i) (decomp_len_lt D₀ i).le (D₀.verts i)
    (D₀.end_mem i) (D₀.interior_not_mem i) (D₀.step_adj i) (decomp_no_backtrack D₀ i)

private theorem tracePath_decomp_bwd {n : ℕ} {T F : List (ℕ × ℕ)}
    [DecidableRel (canonGraph n T).Adj]
    {S : Finset (Fin n)}
    (hsp : ∀ u : Fin n, isSpecialVert n T F u.val = true ↔ u ∈ S)
    (hdeg2 : ∀ v : Fin n, v ∉ S → (canonGraph n T).degree v = 2)
    (D₀ : ForestPathDecomp (canonGraph n T) S) (i : Fin D₀.numPaths) :
    tracePath n T F (D₀.verts i (Fin.last (D₀.len i))).val
        (D₀.verts i ⟨D₀.len i - 1, by have := D₀.len_pos i; omega⟩).val =
      (List.range (D₀.len i + 1)).reverse.map fun j =>
        if h : j ≤ D₀.len i then (D₀.verts i (⟨j, Nat.lt_succ_of_le h⟩ : Fin _).rev).val
        else 0 := by
  have hlen1 := D₀.len_pos i
  have hstep_rev : ∀ r : Fin (D₀.len i),
      (canonGraph n T).Adj (D₀.verts i r.castSucc.rev) (D₀.verts i r.succ.rev) := by
    intro r
    have h1 : r.succ.rev = (⟨D₀.len i - 1 - r.val, by omega⟩ : Fin (D₀.len i)).castSucc := by
      ext; simp [Fin.val_rev]; omega
    have h2 : r.castSucc.rev = (⟨D₀.len i - 1 - r.val, by omega⟩ : Fin (D₀.len i)).succ := by
      ext; simp [Fin.val_rev]; omega
    rw [h1, h2]
    exact (D₀.step_adj i ⟨D₀.len i - 1 - r.val, by omega⟩).symm
  have hback_rev : ∀ r : ℕ, (hr : r + 2 ≤ D₀.len i) →
      D₀.verts i (⟨r, by omega⟩ : Fin (D₀.len i + 1)).rev ≠
      D₀.verts i (⟨r + 2, by omega⟩ : Fin (D₀.len i + 1)).rev := by
    intro r hr hEq
    have h1 : (⟨r, by omega⟩ : Fin (D₀.len i + 1)).rev = ⟨D₀.len i - r, by omega⟩ := by
      ext; simp [Fin.val_rev]
    have h2 : (⟨r + 2, by omega⟩ : Fin (D₀.len i + 1)).rev =
        ⟨D₀.len i - r - 2, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [h1, h2] at hEq
    exact decomp_no_backtrack D₀ i (D₀.len i - r - 2) (by omega)
      (by convert hEq.symm using 2; ext; simp; omega)
  have htr := tracePath_eq_rev_seq hsp hdeg2 hlen1 (decomp_len_lt D₀ i).le
    (fun r => D₀.verts i r.rev)
    (by simpa using D₀.start_mem i)
    (fun r hr0 hrl => by
      have hrv : r.rev.val = D₀.len i - r.val := by rw [Fin.val_rev]; omega
      exact D₀.interior_not_mem i r.rev (by omega) (by omega))
    hstep_rev hback_rev
  have hrev0 : (0 : Fin (D₀.len i + 1)).rev = Fin.last (D₀.len i) := Fin.rev_zero _
  have hrev1 : (⟨1, by omega⟩ : Fin (D₀.len i + 1)).rev = ⟨D₀.len i - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]
  simpa [hrev0, hrev1] using htr

private theorem tracePath_reverse_headD (n : ℕ) (T F : List (ℕ × ℕ)) (s w : ℕ) :
    (tracePath n T F s w).reverse.headD 0 = s := by
  have hgen : ∀ k : ℕ,
      let L := ((List.range k).foldl (fun st _ => traceStep n T F st) (s, (w, [w, s]))).2.2
      2 ≤ L.length ∧ L.reverse.headD 0 = s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (fun st _ => traceStep n T F st) (s, (w, [w, s]))
      dsimp only at ih
      by_cases hsp : isSpecialVert n T F st.2.1 = true
      · rw [traceStep_of_special hsp]; exact ih
      · rw [traceStep_of_not_special (Bool.eq_false_iff.mpr hsp)]
        dsimp only
        refine ⟨by simp; omega, ?_⟩
        rw [List.reverse_cons]
        cases hr : st.2.2.reverse with
        | nil =>
          have h0 := congrArg List.length hr
          simp only [List.length_reverse, List.length_nil] at h0
          omega
        | cons hd tl =>
          rw [hr] at ih; simpa using ih.2
  exact (hgen n).2

/-- Given any forest path decomposition `D₀` on `(canonGraph n T, S)`, produces a reindexed
length-monotone decomposition `D'` whose cutoff and short vertices match `cutoffList` and
`keptIdxList` identically. -/
private theorem exists_aligned_forestPathDecomp {n : ℕ} {T F : List (ℕ × ℕ)}
    [DecidableRel (canonGraph n T).Adj]
    {S : Finset (Fin n)}
    (hsp : ∀ u : Fin n, isSpecialVert n T F u.val = true ↔ u ∈ S)
    (hdeg2 : ∀ v : Fin n, v ∉ S → (canonGraph n T).degree v = 2)
    (D₀ : ForestPathDecomp (canonGraph n T) S) (p0 : ℕ) :
    ∃ D' : ForestPathDecomp (canonGraph n T) S,
      Monotone D'.len ∧
      let ps := sortPathsByLen (rawPaths n T F)
      cutoffList p0 ps = fenCutoff p0 D'.len ∧
      ∀ u : Fin n,
        u.val ∈ keptIdxList n T F ps (cutoffList p0 ps) ↔
          u ∈ fenShortVerts D' (fenCutoff p0 D'.len) := by
  classical
  let orientVerts (i : Fin D₀.numPaths) (k : Fin (D₀.len i + 1)) : Fin n :=
    if (D₀.verts i 0).val < (D₀.verts i (Fin.last (D₀.len i))).val then
      D₀.verts i k
    else D₀.verts i k.rev
  let orientPath (i : Fin D₀.numPaths) : List ℕ :=
    (List.range (D₀.len i + 1)).reverse.map fun j =>
      if h : j ≤ D₀.len i then (orientVerts i ⟨j, Nat.lt_succ_of_le h⟩).val else 0
  have horient_len : ∀ i, (orientPath i).length = D₀.len i + 1 := fun i => by simp [orientPath]
  have horient_head : ∀ i, (orientPath i).headD 0 = (orientVerts i (Fin.last (D₀.len i))).val := by
    intro i
    dsimp only [orientPath]
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, List.headD_cons]
    simp only [le_rfl, ↓reduceDIte]
    rfl
  have horient_rev_head : ∀ i, (orientPath i).reverse.headD 0 = (orientVerts i 0).val := by
    intro i
    dsimp only [orientPath]
    rw [List.map_reverse, List.reverse_reverse, List.range_succ_eq_map, List.map_cons,
      List.headD_cons]
    simp only [Nat.zero_le, ↓reduceDIte]
    rfl
  have horient_mem : ∀ i (x : Fin n),
      x.val ∈ orientPath i ↔ ∃ k : Fin (D₀.len i + 1), D₀.verts i k = x := by
    intro i x
    simp only [orientPath, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨j, hj, hEq⟩
      have hjle : j ≤ D₀.len i := by omega
      simp only [hjle, ↓reduceDIte] at hEq
      have hfx : orientVerts i ⟨j, hj⟩ = x := Fin.ext hEq
      dsimp only [orientVerts] at hfx
      split_ifs at hfx
      · exact ⟨⟨j, hj⟩, hfx⟩
      · exact ⟨Fin.rev ⟨j, hj⟩, hfx⟩
    · rintro ⟨k, rfl⟩
      dsimp only [orientVerts]
      split_ifs with h
      · exact ⟨k.val, k.isLt, by simp only [show k.val ≤ D₀.len i by omega, ↓reduceDIte]⟩
      · refine ⟨k.rev.val, k.rev.isLt, ?_⟩
        simp only [show k.rev.val ≤ D₀.len i by omega, ↓reduceDIte]
        have : (⟨k.rev.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (D₀.len i + 1)).rev = k := by
          rw [Fin.eta, Fin.rev_rev]
        rw [this]
  have horient_inj : Function.Injective orientPath := by
    intro i₁ i₂ heq
    have hhd : orientVerts i₁ (Fin.last (D₀.len i₁)) = orientVerts i₂ (Fin.last (D₀.len i₂)) :=
      Fin.ext (by rw [← horient_head i₁, ← horient_head i₂, heq])
    have hlst : orientVerts i₁ 0 = orientVerts i₂ 0 :=
      Fin.ext (by rw [← horient_rev_head i₁, ← horient_rev_head i₂, heq])
    have hp : ∀ i, s(orientVerts i 0, orientVerts i (Fin.last (D₀.len i))) =
        s(D₀.verts i 0, D₀.verts i (Fin.last (D₀.len i))) := fun i => by
      dsimp only [orientVerts]; split_ifs
      · rfl
      · simp only [Fin.rev_zero, Fin.rev_last, Sym2.eq_swap]
    exact D₀.ends_inj i₁ i₂ (by rw [← hp i₁, ← hp i₂, hlst, hhd])
  have htrace_of_adj : ∀ (s w : Fin n), s ∈ S → (canonGraph n T).Adj s w →
      ∃ (i : Fin D₀.numPaths),
        (s = D₀.verts i 0 ∧ w = D₀.verts i ⟨1, by have := D₀.len_pos i; omega⟩ ∧
          (tracePath n T F s.val w.val).headD 0 = (D₀.verts i (Fin.last (D₀.len i))).val ∧
          (tracePath n T F s.val w.val).reverse.getD 1 0 = w.val ∧
          (s.val < (D₀.verts i (Fin.last (D₀.len i))).val →
            tracePath n T F s.val w.val = orientPath i)) ∨
        (s = D₀.verts i (Fin.last (D₀.len i)) ∧
          w = D₀.verts i ⟨D₀.len i - 1, by have := D₀.len_pos i; omega⟩ ∧
          (tracePath n T F s.val w.val).headD 0 = (D₀.verts i 0).val ∧
          (tracePath n T F s.val w.val).reverse.getD 1 0 = w.val ∧
          (s.val < (D₀.verts i 0).val →
            tracePath n T F s.val w.val = orientPath i)) := by
    intro s w hs hadj
    obtain ⟨i, k, hk⟩ := D₀.edge_surj s(s, w) hadj
    have hlen1 := D₀.len_pos i
    have hfwd := tracePath_decomp_fwd hsp hdeg2 D₀ i
    have hbwd := tracePath_decomp_bwd hsp hdeg2 D₀ i
    rcases Sym2.eq_iff.mp hk with ⟨hs_eq, hw_eq⟩ | ⟨hw_eq, hs_eq⟩
    · have hk0 : k.val = 0 := by
        by_contra hne
        exact D₀.interior_not_mem i k.castSucc (by simp; omega) k.isLt (hs_eq ▸ hs)
      have hs0 : s = D₀.verts i 0 := hs_eq.symm.trans (congrArg (D₀.verts i) (Fin.ext hk0))
      have hw1 : w = D₀.verts i ⟨1, by omega⟩ :=
        hw_eq.symm.trans (congrArg (D₀.verts i) (Fin.ext (by simp [hk0])))
      refine ⟨i, Or.inl ⟨hs0, hw1, ?_, ?_, ?_⟩⟩
      · rw [hs0, hw1, hfwd, List.range_succ, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons,
          List.headD_cons]
        simp only [le_rfl, ↓reduceDIte]; rfl
      · rw [hs0, hw1, hfwd, List.map_reverse, List.reverse_reverse,
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        simp only [hlen1, ↓reduceDIte]
      · intro hlt
        rw [hs0, hw1, hfwd]
        dsimp only [orientPath, orientVerts]
        have hlt' : (D₀.verts i 0).val < (D₀.verts i (Fin.last (D₀.len i))).val := by rwa [← hs0]
        simp only [hlt', ↓reduceIte]
    · have hkl : k.val = D₀.len i - 1 := by
        by_contra hne
        exact D₀.interior_not_mem i k.succ (by simp) (by simp; omega) (hs_eq ▸ hs)
      have hsl : s = D₀.verts i (Fin.last (D₀.len i)) :=
        hs_eq.symm.trans (congrArg (D₀.verts i) (Fin.ext (by simp [hkl]; omega)))
      have hwm : w = D₀.verts i ⟨D₀.len i - 1, by omega⟩ :=
        hw_eq.symm.trans (congrArg (D₀.verts i) (Fin.ext hkl))
      refine ⟨i, Or.inr ⟨hsl, hwm, ?_, ?_, ?_⟩⟩
      · rw [hsl, hwm, hbwd, List.range_succ, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons,
          List.headD_cons]
        simp only [le_rfl, ↓reduceDIte]
        have : (⟨D₀.len i, Nat.lt_succ_of_le le_rfl⟩ : Fin (D₀.len i + 1)).rev = 0 :=
          Fin.rev_last _
        rw [this]
      · rw [hsl, hwm, hbwd, List.map_reverse, List.reverse_reverse,
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
        simp only [hlen1, ↓reduceDIte]
        rfl
      · intro hlt
        rw [hsl, hwm, hbwd]
        dsimp only [orientPath, orientVerts]
        have hnot : ¬ (D₀.verts i 0).val < (D₀.verts i (Fin.last (D₀.len i))).val := by
          rw [← hsl]; omega
        simp only [hnot, ↓reduceIte]
  have hraw_mem : ∀ p : List ℕ, p ∈ rawPaths n T F ↔ ∃ i : Fin D₀.numPaths, p = orientPath i := by
    intro p
    rw [mem_rawPaths_iff]
    constructor
    · rintro ⟨s, ⟨hs_lt, hs_sp⟩, ⟨w, hw_nbr, rfl⟩, hlt⟩
      obtain ⟨hw_lt, hadj⟩ := (mem_edgeListNbrs_iff n T ⟨s, hs_lt⟩ w).mp hw_nbr
      obtain ⟨i, ⟨_, _, hhd, _, htr⟩ | ⟨_, _, hhd, _, htr⟩⟩ :=
        htrace_of_adj ⟨s, hs_lt⟩ ⟨w, hw_lt⟩ ((hsp _).mp hs_sp) hadj
      · rw [hhd] at hlt; exact ⟨i, htr hlt⟩
      · rw [hhd] at hlt; exact ⟨i, htr hlt⟩
    · rintro ⟨i, rfl⟩
      have hlen1 := D₀.len_pos i
      by_cases hdir : (D₀.verts i 0).val < (D₀.verts i (Fin.last (D₀.len i))).val
      · let s := D₀.verts i 0
        let w := D₀.verts i ⟨1, by omega⟩
        have hadj : (canonGraph n T).Adj s w := D₀.step_adj i ⟨0, hlen1⟩
        obtain ⟨i', ⟨hs0, hw1, hhd, _, htr⟩ | ⟨hsl, hwm, _, _, _⟩⟩ :=
          htrace_of_adj s w (D₀.start_mem i) hadj
        · have hi_eq : i' = i := by
            have heq : s(D₀.verts i' (⟨0, D₀.len_pos i'⟩ : Fin _).castSucc,
                D₀.verts i' (⟨0, D₀.len_pos i'⟩ : Fin _).succ) =
                s(D₀.verts i (⟨0, hlen1⟩ : Fin _).castSucc,
                D₀.verts i (⟨0, hlen1⟩ : Fin _).succ) := by
              change s(D₀.verts i' 0, D₀.verts i' ⟨1, _⟩) = s(s, w); rw [hs0, hw1]
            exact (D₀.edge_inj i' i _ _ heq).1
          subst i'
          refine ⟨s.val, ⟨s.isLt, (hsp s).mpr (D₀.start_mem i)⟩,
            ⟨w.val, (mem_edgeListNbrs_iff n T s w.val).mpr ⟨w.isLt, hadj⟩, htr hdir⟩, ?_⟩
          rw [← htr hdir, hhd]; exact hdir
        · exfalso
          have hlen1' := D₀.len_pos i'
          have heq :
              s(D₀.verts i' (⟨D₀.len i' - 1, by omega⟩ : Fin _).castSucc,
                D₀.verts i' (⟨D₀.len i' - 1, by omega⟩ : Fin _).succ) =
              s(D₀.verts i (⟨0, hlen1⟩ : Fin _).castSucc,
                D₀.verts i (⟨0, hlen1⟩ : Fin _).succ) := by
            have h1 : (⟨D₀.len i' - 1, by omega⟩ : Fin (D₀.len i')).succ =
                Fin.last (D₀.len i') := Fin.ext (by simp; omega)
            rw [h1, Sym2.eq_swap]
            change s(D₀.verts i' (Fin.last _), D₀.verts i' ⟨D₀.len i' - 1, _⟩) = s(s, w)
            rw [hsl, hwm]
          have hi_eq := (D₀.edge_inj i' i _ _ heq).1
          subst i'; exact D₀.start_ne_end i hsl
      · let s := D₀.verts i (Fin.last (D₀.len i))
        let w := D₀.verts i ⟨D₀.len i - 1, by omega⟩
        have hrev_lt : s.val < (D₀.verts i 0).val := by
          have := Fin.val_ne_of_ne (D₀.start_ne_end i); omega
        have hadj : (canonGraph n T).Adj s w := by
          have h1 : (⟨D₀.len i - 1, by omega⟩ : Fin (D₀.len i)).succ = Fin.last (D₀.len i) :=
            Fin.ext (by simp; omega)
          have h2 := (D₀.step_adj i ⟨D₀.len i - 1, by omega⟩).symm
          rwa [h1] at h2
        obtain ⟨i', ⟨hs0, hw1, _, _, _⟩ | ⟨hsl, hwm, hhd, _, htr⟩⟩ :=
          htrace_of_adj s w (D₀.end_mem i) hadj
        · exfalso
          have heq : s(D₀.verts i' (⟨0, D₀.len_pos i'⟩ : Fin _).castSucc,
              D₀.verts i' (⟨0, D₀.len_pos i'⟩ : Fin _).succ) =
              s(D₀.verts i (⟨D₀.len i - 1, by omega⟩ : Fin _).castSucc,
              D₀.verts i (⟨D₀.len i - 1, by omega⟩ : Fin _).succ) := by
            have h1 : (⟨D₀.len i - 1, by omega⟩ : Fin (D₀.len i)).succ = Fin.last (D₀.len i) :=
              Fin.ext (by simp; omega)
            rw [h1]
            conv_rhs => rw [Sym2.eq_swap]
            change s(D₀.verts i' 0, D₀.verts i' ⟨1, _⟩) = s(s, w); rw [hs0, hw1]
          have hi_eq := (D₀.edge_inj i' i _ _ heq).1
          subst i'; exact D₀.start_ne_end i hs0.symm
        · have hi_eq : i' = i := by
            have hlen1' := D₀.len_pos i'
            have heq :
                s(D₀.verts i' (⟨D₀.len i' - 1, by omega⟩ : Fin _).castSucc,
                  D₀.verts i' (⟨D₀.len i' - 1, by omega⟩ : Fin _).succ) =
                s(D₀.verts i (⟨D₀.len i - 1, by omega⟩ : Fin _).castSucc,
                  D₀.verts i (⟨D₀.len i - 1, by omega⟩ : Fin _).succ) := by
              have h1 : (⟨D₀.len i' - 1, by omega⟩ : Fin (D₀.len i')).succ =
                  Fin.last (D₀.len i') := Fin.ext (by simp; omega)
              have h2 : (⟨D₀.len i - 1, by omega⟩ : Fin (D₀.len i)).succ = Fin.last (D₀.len i) :=
                Fin.ext (by simp; omega)
              rw [h1, h2]
              change s(D₀.verts i' ⟨D₀.len i' - 1, _⟩, D₀.verts i' (Fin.last _)) = s(w, s)
              rw [hsl, hwm]
            exact (D₀.edge_inj i' i _ _ heq).1
          subst i'
          refine ⟨s.val, ⟨s.isLt, (hsp s).mpr (D₀.end_mem i)⟩,
            ⟨w.val, (mem_edgeListNbrs_iff n T s w.val).mpr ⟨w.isLt, hadj⟩, htr hrev_lt⟩, ?_⟩
          rw [← htr hrev_lt, hhd]; exact hrev_lt
  have hraw_nd : (rawPaths n T F).Nodup := by
    rw [rawPaths_eq_flatMap, List.nodup_flatMap]
    refine ⟨fun s hs => ?_, (List.nodup_range.filter _).imp fun {s₁ s₂} hne => ?_⟩
    · have hs_lt : s < n := List.mem_range.mp (List.mem_of_mem_filter hs)
      have hs_S : (⟨s, hs_lt⟩ : Fin n) ∈ S := (hsp ⟨s, hs_lt⟩).mp (List.mem_filter.mp hs).2
      refine List.Nodup.filter _ (List.Nodup.map_on (fun w₁ hw₁ w₂ hw₂ heq => ?_)
        (List.nodup_range.filter _))
      obtain ⟨hw1_lt, hadj1⟩ := (mem_edgeListNbrs_iff n T ⟨s, hs_lt⟩ w₁).mp hw₁
      obtain ⟨hw2_lt, hadj2⟩ := (mem_edgeListNbrs_iff n T ⟨s, hs_lt⟩ w₂).mp hw₂
      obtain ⟨_, ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩⟩ :=
        htrace_of_adj ⟨s, hs_lt⟩ ⟨w₁, hw1_lt⟩ hs_S hadj1
      all_goals
        obtain ⟨_, ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩⟩ :=
          htrace_of_adj ⟨s, hs_lt⟩ ⟨w₂, hw2_lt⟩ hs_S hadj2
        all_goals (dsimp only at h1 h2; rw [← h1, ← h2, heq])
    · dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_filter, List.mem_map, decide_eq_true_eq] at hp1 hp2
      obtain ⟨⟨w₁, _, rfl⟩, _⟩ := hp1
      obtain ⟨⟨w₂, _, heq2⟩, _⟩ := hp2
      exact hne ((tracePath_reverse_headD n T F s₁ w₁).symm.trans
        (by rw [← heq2]; exact tracePath_reverse_headD n T F s₂ w₂))
  set ps := sortPathsByLen (rawPaths n T F)
  have hperm_ps : ps.Perm ((List.finRange D₀.numPaths).map orientPath) := by
    refine (sortPathsByLen_perm _).trans
      ((List.perm_ext_iff_of_nodup hraw_nd
        ((List.nodup_finRange D₀.numPaths).map horient_inj)).mpr fun p => ?_)
    rw [hraw_mem, List.mem_map]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi.symm⟩, fun ⟨i, _, hi⟩ => ⟨i, hi.symm⟩⟩
  have hps_len : ps.length = D₀.numPaths := by simpa using hperm_ps.length_eq
  have hps_nd : ps.Nodup :=
    hperm_ps.nodup_iff.mpr ((List.nodup_finRange D₀.numPaths).map horient_inj)
  have hex_idx : ∀ j : Fin D₀.numPaths,
      ∃ i : Fin D₀.numPaths, ps[j.val]'(by rw [hps_len]; exact j.isLt) = orientPath i := by
    intro j
    obtain ⟨i, _, hi⟩ :=
      List.mem_map.mp (hperm_ps.subset (List.getElem_mem (by rw [hps_len]; exact j.isLt)))
    exact ⟨i, hi.symm⟩
  let σFun : Fin D₀.numPaths → Fin D₀.numPaths := fun j => Classical.choose (hex_idx j)
  have hσ_eq : ∀ j : Fin D₀.numPaths,
      ps[j.val]'(by rw [hps_len]; exact j.isLt) = orientPath (σFun j) :=
    fun j => Classical.choose_spec (hex_idx j)
  have hσ_inj : Function.Injective σFun := fun j₁ j₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hps_nd).mp (by rw [hσ_eq j₁, hσ_eq j₂, heq]))
  let σ : Equiv.Perm (Fin D₀.numPaths) :=
    Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  let D' : ForestPathDecomp (canonGraph n T) S :=
    { numPaths := D₀.numPaths
      len := fun j => D₀.len (σ j)
      len_pos := fun j => D₀.len_pos (σ j)
      verts := fun j => D₀.verts (σ j)
      start_mem := fun j => D₀.start_mem (σ j)
      end_mem := fun j => D₀.end_mem (σ j)
      start_ne_end := fun j => D₀.start_ne_end (σ j)
      interior_not_mem := fun j => D₀.interior_not_mem (σ j)
      step_adj := fun j => D₀.step_adj (σ j)
      interior_inj := fun i₁ i₂ k₁ k₂ h1 h2 h3 h4 heq => by
        obtain ⟨hi, hk⟩ := D₀.interior_inj (σ i₁) (σ i₂) k₁ k₂ h1 h2 h3 h4 heq
        exact ⟨σ.injective hi, hk⟩
      interior_surj := fun v hv => by
        obtain ⟨i, k, h1, h2, h3⟩ := D₀.interior_surj v hv
        obtain ⟨j, rfl⟩ := σ.surjective i
        exact ⟨j, k, h1, h2, h3⟩
      edge_inj := fun i₁ i₂ k₁ k₂ heq => by
        obtain ⟨hi, hk⟩ := D₀.edge_inj (σ i₁) (σ i₂) k₁ k₂ heq
        exact ⟨σ.injective hi, hk⟩
      edge_surj := fun e he => by
        obtain ⟨i, k, hk⟩ := D₀.edge_surj e he
        obtain ⟨j, rfl⟩ := σ.surjective i
        exact ⟨j, k, hk⟩
      ends_inj := fun i₁ i₂ heq => σ.injective (D₀.ends_inj (σ i₁) (σ i₂) heq)
      numPaths_le := D₀.numPaths_le
      numPaths_eq_zero := D₀.numPaths_eq_zero }
  have hD'_num : D'.numPaths = D₀.numPaths := rfl
  have hps_D' : ps.length = D'.numPaths := hps_len.trans hD'_num.symm
  have hps_get_len : ∀ j : Fin D'.numPaths, (ps.getD j.val []).length = D'.len j + 1 := fun j => by
    rw [List.getD_eq_getElem ps [] (by rw [hps_D']; exact j.isLt), hσ_eq j]
    exact horient_len (σ j)
  have hD'_mono : Monotone D'.len := by
    intro j₁ j₂ hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · have hj1_lt : j₁.val < ps.length := by rw [hps_D']; exact j₁.isLt
      have hj2_lt : j₂.val < ps.length := by rw [hps_D']; exact j₂.isLt
      have hpw : ps[j₁.val].length ≤ ps[j₂.val].length :=
        List.pairwise_iff_getElem.mp (sortPathsByLen_pairwise (rawPaths n T F))
          j₁.val j₂.val hj1_lt hj2_lt hlt
      have h1 := hps_get_len j₁; rw [List.getD_eq_getElem ps [] hj1_lt] at h1
      have h2 := hps_get_len j₂; rw [List.getD_eq_getElem ps [] hj2_lt] at h2
      omega
  have hsum_eq : ∀ k ≤ D'.numPaths, shortEdgeSumList p0 ps k = fenShortEdgeSum p0 D'.len k := by
    intro k
    induction k with
    | zero => intro _; rw [fenShortEdgeSum_zero, shortEdgeSumList_zero]
    | succ k ih =>
      intro hk
      have hkl : k < D'.numPaths := by omega
      have hkl_ps : k < ps.length := by rw [hps_D']; exact hkl
      rw [fenShortEdgeSum_succ p0 D'.len hkl, ← ih (by omega), shortEdgeSumList_eq,
        shortEdgeSumList_eq]
      have htake : ps.take (k + 1) = ps.take k ++ [ps[k]'hkl_ps] :=
        List.take_succ_eq_append_getElem hkl_ps
      rw [htake, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.length_append, List.length_tail]
      have hpk := hps_get_len ⟨k, hkl⟩
      rw [List.getD_eq_getElem ps [] hkl_ps] at hpk
      omega
  have hcut_eq : cutoffList p0 ps = fenCutoff p0 D'.len := by
    set i₀ := fenCutoff p0 D'.len
    have hi0_le : i₀ ≤ D'.numPaths := fenCutoff_le p0 D'.len
    set pred : ℕ → Bool := fun i =>
      decide (12 * shortEdgeSumList p0 ps i + 6 * ps.length + 2 ≤ (ps.getD i []).length - 1)
    have hpred_false : ∀ k < i₀, pred k = false := fun k hk => by
      have hkl : k < D'.numPaths := lt_of_lt_of_le hk hi0_le
      have hlt := fenCutoff_lt_of_lt p0 D'.len hk hkl
      have hsk := hsum_eq k (by omega)
      have hpk := hps_get_len ⟨k, hkl⟩
      dsimp only [pred]; rw [decide_eq_false_iff_not, hsk, hps_D', hpk]; omega
    rw [cutoffList_eq_getD]
    change ((List.range ps.length).filter pred).getD 0 ps.length = i₀
    rcases fenCutoff_spec p0 D'.len with heq | ⟨hlt, hge⟩
    · have hnil : (List.range ps.length).filter pred = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk; rw [List.mem_range, hps_D'] at hk
        have hk' : k < i₀ := by dsimp only [i₀]; omega
        rw [hpred_false k hk']; decide
      rw [hnil]; simp only [List.getD_nil, hps_D']; exact heq.symm
    · have hpred_true : pred i₀ = true := by
        have hsi := hsum_eq i₀ hi0_le
        have hpi := hps_get_len ⟨i₀, hlt⟩
        dsimp only [pred]; rw [decide_eq_true_eq, hsi, hps_D', hpi]
        dsimp only [i₀]; omega
      have hsplit : List.range ps.length =
          List.range i₀ ++ i₀ :: (List.range (ps.length - (i₀ + 1))).map (· + (i₀ + 1)) := by
        have h1 : ps.length = i₀ + (1 + (ps.length - (i₀ + 1))) := by
          rw [hps_D']; dsimp only [i₀]; omega
        conv_lhs => rw [h1]
        rw [List.range_add, List.range_add, List.range_one, List.map_append, List.map_singleton,
          Nat.add_zero, List.map_map]
        congr 1
        simp only [List.singleton_append, List.cons.injEq, true_and]
        exact List.map_congr_left fun x _ => by simp only [Function.comp_apply]; omega
      have hnil_pref : (List.range i₀).filter pred = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk; rw [hpred_false k (List.mem_range.mp hk)]; decide
      rw [hsplit, List.filter_append, hnil_pref, List.nil_append, List.filter_cons]
      simp only [hpred_true, ↓reduceIte, List.getD_cons_zero]
  refine ⟨D', hD'_mono, hcut_eq, fun u => ?_⟩
  rw [hcut_eq, mem_fenShortVerts_iff, mem_keptIdxList_iff]
  set i₀ := fenCutoff p0 D'.len
  simp only [u.isLt, true_and, hsp u]
  constructor
  · rintro (huS | ⟨q, hq_take, hmem_q⟩)
    · exact Or.inl huS
    · by_cases huS : u ∈ S
      · exact Or.inl huS
      · right
        obtain ⟨idx, hidx, hq_eq⟩ := List.getElem_of_mem hq_take
        have hidx_i0 : idx < i₀ := by rw [List.length_take] at hidx; omega
        have hidx_ps : idx < ps.length := by rw [List.length_take] at hidx; omega
        have hidx_l : idx < D'.numPaths := by rw [← hps_D']; exact hidx_ps
        have hq_ps : q = ps[idx]'hidx_ps := by rw [← hq_eq, List.getElem_take]
        rw [hq_ps, hσ_eq ⟨idx, hidx_l⟩] at hmem_q
        obtain ⟨k, hk_eq⟩ := (horient_mem (σ ⟨idx, hidx_l⟩) u).mp hmem_q
        have hk0 : 0 < k.val := by
          by_contra h0
          have hk_eq0 : k = 0 := Fin.ext (by change k.val = 0; omega)
          exact huS (hk_eq ▸ hk_eq0 ▸ D'.start_mem ⟨idx, hidx_l⟩)
        have hkl : k.val < D'.len ⟨idx, hidx_l⟩ := by
          by_contra hl
          have hkle : k.val < D'.len ⟨idx, hidx_l⟩ + 1 := k.isLt
          have hk_eql : k = Fin.last (D'.len ⟨idx, hidx_l⟩) :=
            Fin.ext (by change k.val = D'.len ⟨idx, hidx_l⟩; omega)
          exact huS (hk_eq ▸ hk_eql ▸ D'.end_mem ⟨idx, hidx_l⟩)
        exact ⟨⟨idx, hidx_l⟩, hidx_i0, k, hk0, hkl, hk_eq⟩
  · rintro (huS | ⟨j, hj_lt, k, _, _, hk_eq⟩)
    · exact Or.inl huS
    · right
      have hj_ps : j.val < ps.length := by rw [hps_D']; exact j.isLt
      refine ⟨ps[j.val]'hj_ps, ?_, ?_⟩
      · have hlt_take : j.val < (ps.take i₀).length := by
          rw [List.length_take]; dsimp only [i₀] at *; omega
        rw [← List.getElem_take (h := hlt_take)]
        exact List.getElem_mem hlt_take
      · rw [hσ_eq j]
        exact (horient_mem (σ j) u).mpr ⟨k, hk_eq⟩

private theorem eq_transport_fe {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    {S : Finset (Fin n)} (D : ForestPathDecomp G₂ S) (p0 : ℕ)
    (hmono : Monotone D.len) :
    Monotone (h ▸ D : ForestPathDecomp G₁ S).len ∧
    fenShortVerts (h ▸ D : ForestPathDecomp G₁ S)
      (fenCutoff p0 (h ▸ D : ForestPathDecomp G₁ S).len) =
      fenShortVerts D (fenCutoff p0 D.len) ∧
    fenShortEdgeSum p0 (h ▸ D : ForestPathDecomp G₁ S).len
      (fenCutoff p0 (h ▸ D : ForestPathDecomp G₁ S).len) =
      fenShortEdgeSum p0 D.len (fenCutoff p0 D.len) := by
  subst h; exact ⟨hmono, rfl, rfl⟩

/-! ### 2. Full Soundness and Size Bounds for `feKernel` -/

/-- Exact decision equivalence and size bounds for `feKernel` on every `BRACInstance`. -/
private theorem feKernel_spec (inst : BRACInstance) :
    (feKernel inst ∈ BRAC ↔ inst ∈ BRAC) ∧
    (feKernelVerts inst).length + numEdges (feKernel inst) ≤
      (36 * feParam inst) ^ (4 * feParam inst) := by
  classical
  set V2 := twoCoreList inst.graph
  set n2 := V2.length
  set E2 := kernelEdges inst.graph V2
  set T := (spanningForest n2 E2).2.1
  set F := (spanningForest n2 E2).2.2
  have hV2_nd : V2.Nodup := nodup_twoCoreList inst.graph
  have hV2_sub : ∀ u ∈ V2, u ∈ inst.graph.vertices := fun _ h =>
    mem_twoCoreList_subset_vertices inst.graph h
  have hE2_nd : E2.Nodup := nodup_kernelEdges inst.graph V2
  have hE2_valid : ValidCanonEdges n2 E2 := (validCanonEdges_iff n2 E2).mpr fun e he => by
    have h := (mem_kernelEdges_iff inst.graph V2 e.1 e.2).mp he
    exact ⟨h.1, h.2.1⟩
  obtain ⟨hndT, hndF, hTin, hFin, hdisj, hcov, hacyc, _⟩ :=
    spanningForest_spec n2 E2 hE2_valid hE2_nd
  change T.Nodup at hndT; change F.Nodup at hndF
  change ∀ e, e ∈ T → e ∈ E2 at hTin; change ∀ e, e ∈ F → e ∈ E2 at hFin
  change ∀ e, e ∈ T → e ∉ F at hdisj; change ∀ e, e ∈ E2 → e ∈ T ∨ e ∈ F at hcov
  change (canonGraph n2 T).IsAcyclic at hacyc
  have hvT : ValidCanonEdges n2 T := (validCanonEdges_iff n2 T).mpr fun e he =>
    (validCanonEdges_iff n2 E2).mp hE2_valid e (hTin e he)
  have hvF : ValidCanonEdges n2 F := (validCanonEdges_iff n2 F).mpr fun e he =>
    (validCanonEdges_iff n2 E2).mp hE2_valid e (hFin e he)
  let V2S : Set {w // w ∈ inst.graph.vertices} := (twoCoreVerts inst.graph.induced : Set _)
  let G' := inst.graph.induced.induce V2S
  let iso2 : canonGraph n2 E2 ≃g G' :=
    { toFun := fun i =>
        let hv : V2[i.val] ∈ inst.graph.vertices := hV2_sub _ (List.getElem_mem i.isLt)
        ⟨⟨V2[i.val], hv⟩, (mem_twoCoreList_iff inst.graph ⟨V2[i.val], hv⟩).mp
          (List.getElem_mem i.isLt)⟩
      invFun := fun v => ⟨V2.idxOf v.1.1,
        List.idxOf_lt_length_of_mem ((mem_twoCoreList_iff inst.graph v.1).mpr v.2)⟩
      left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hV2_nd i.val i.isLt)
      right_inv := fun v => Subtype.ext (Subtype.ext
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem
          ((mem_twoCoreList_iff inst.graph v.1).mpr v.2))))
      map_rel_iff' := by
        intro a b
        change inst.graph.toSimpleGraph.Adj V2[a.val] V2[b.val] ↔ (canonGraph n2 E2).Adj a b
        rw [canonGraph_adj_iff, mem_kernelEdges_iff, mem_kernelEdges_iff,
          List.getD_eq_getElem V2 0 a.isLt, List.getD_eq_getElem V2 0 b.isLt]
        constructor
        · intro hadj
          have hne : a ≠ b := fun h => hadj.ne (by simp [h])
          refine ⟨hne, ?_⟩
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact Or.inl ⟨hlt, b.isLt, hadj⟩
          · exact Or.inr ⟨hlt, a.isLt, hadj.symm⟩
        · rintro ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
          · exact h
          · exact h.symm }
  have hmin2 : ∀ v : Fin n2, 2 ≤ (canonGraph n2 E2).degree v := by
    intro v
    rw [iso2.degree_eq v |>.symm]
    exact two_le_degree_twoCore inst.graph.induced (iso2 v)
  have hF_le_fe : F.length ≤ feParam inst := by
    have h1 : F.length ≤ feedbackEdgeNum (canonGraph n2 E2) :=
      spanningForest_F_length_le n2 E2 hE2_valid hE2_nd
    have h2 : feedbackEdgeNum (canonGraph n2 E2) = feedbackEdgeNum G' :=
      Iso.feedbackEdgeNum_eq iso2
    have h3 : feedbackEdgeNum G' ≤ feParam inst :=
      feedbackEdgeNum_induce_le inst.graph.induced (twoCoreVerts inst.graph.induced : Set _)
    omega
  by_cases hFempty : F.isEmpty = true
  · have hFnil : F = [] := List.isEmpty_iff.mp hFempty
    have hG2_eq_T : canonGraph n2 E2 = canonGraph n2 T := by
      ext u v
      rw [canonGraph_adj_iff, canonGraph_adj_iff]
      constructor
      · rintro ⟨hne, h | h⟩
        · rcases hcov _ h with hT | hF
          · exact ⟨hne, Or.inl hT⟩
          · rw [hFnil] at hF; simp at hF
        · rcases hcov _ h with hT | hF
          · exact ⟨hne, Or.inr hT⟩
          · rw [hFnil] at hF; simp at hF
      · rintro ⟨hne, h | h⟩
        · exact ⟨hne, Or.inl (hTin _ h)⟩
        · exact ⟨hne, Or.inr (hTin _ h)⟩
    have hG2_acyc : (canonGraph n2 E2).IsAcyclic := by rw [hG2_eq_T]; exact hacyc
    have hG'_acyc : G'.IsAcyclic := fun u c hc =>
      hG2_acyc (c.map iso2.symm.toHom) (hc.map iso2.symm.injective)
    have h2c_empty : twoCoreVerts inst.graph.induced = ∅ := by
      by_contra hne
      obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hcc : 1 ≤ Nat.card G'.ConnectedComponent := by
        have : Nonempty G'.ConnectedComponent := ⟨G'.connectedComponentMk ⟨v₀, hv₀⟩⟩
        exact Nat.card_pos
      have hec := card_edgeFinset_add_card_cc_of_isAcyclic hG'_acyc
      have hsum : 2 * Fintype.card V2S ≤
          ∑ v, G'.degree v := by
        calc _ = ∑ _v : V2S, 2 := by simp [mul_comm]
          _ ≤ ∑ v, G'.degree v :=
              Finset.sum_le_sum fun v _ => two_le_degree_twoCore inst.graph.induced v
      have hhand := G'.sum_degrees_eq_twice_card_edges
      omega
    have hV2_nil : V2 = [] := by
      cases h : V2 with
      | nil => rfl
      | cons a tl =>
        have ha : a ∈ V2 := by rw [h]; exact List.mem_cons_self
        have ha_mem := (mem_twoCoreList_iff inst.graph ⟨a, hV2_sub a ha⟩).mp ha
        rw [h2c_empty] at ha_mem
        exact absurd ha_mem (Finset.notMem_empty _)
    have hKV : feKernelVerts inst = [] := by
      change (if F.isEmpty then [] else _) = []
      simp [hFempty]
    have hmem_iff : feKernel inst ∈ BRAC ↔ inst ∈ BRAC := by
      rw [feKernel_eq, hKV,
        rebuildKernelInstance_mem_iff inst List.nodup_nil (fun _ h => nomatch h),
        ← hasBRACDrawing_twoCoreList_iff inst]
      let isoEmpty : inst.graph.induced.induce {v | v.1 ∈ ([] : List ℕ)} ≃g
          inst.graph.induced.induce {v | v.1 ∈ twoCoreList inst.graph} :=
        { toFun := fun x => absurd x.2 (by simp)
          invFun := fun x =>
            have hnil : x.1.1 ∈ ([] : List ℕ) := hV2_nil ▸ x.2
            absurd hnil (by simp)
          left_inv := fun x => absurd x.2 (by simp)
          right_inv := fun x =>
            have hnil : x.1.1 ∈ ([] : List ℕ) := hV2_nil ▸ x.2
            absurd hnil (by simp)
          map_rel_iff' := fun {a _} => absurd a.2 (by simp) }
      have h1 := hasBRACDrawing_iso_iff isoEmpty (b := inst.b)
        (β := fun e => inst.betaFn (Sym2.map Subtype.val e))
      have hβ : (fun x => inst.betaFn (Sym2.map Subtype.val (Sym2.map isoEmpty x))) =
          (fun e => inst.betaFn (Sym2.map Subtype.val e)) := by
        funext e; induction e using Sym2.ind with | _ x _ => exact absurd x.2 (by simp)
      rwa [hβ] at h1
    have hE0 : numEdges (feKernel inst) = 0 := by
      rw [feKernel_eq, hKV, numEdges_rebuildKernelInstance]; rfl
    refine ⟨hmem_iff, ?_⟩
    rw [hKV, hE0]
    simp only [List.length_nil, add_zero]
    exact Nat.zero_le _
  · have hF_pos : 1 ≤ F.length :=
      List.length_pos_iff.mpr fun h => hFempty (by simp [h])
    let F_fin : Finset (Sym2 (Fin n2)) :=
      F.attach.toFinset.image fun e =>
        let he := (validCanonEdges_iff n2 F).mp hvF e.1 e.2
        s((⟨e.1.1, lt_trans he.1 he.2⟩ : Fin n2), ⟨e.1.2, he.2⟩)
    have hmem_Ffin : ∀ u v : Fin n2,
        s(u, v) ∈ F_fin ↔ (u.val, v.val) ∈ F ∨ (v.val, u.val) ∈ F := by
      intro u v
      simp only [F_fin, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨e, he, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 : e = (u.val, v.val) := Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
          exact Or.inl (h1 ▸ he)
        · have h1 : e = (v.val, u.val) := Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
          exact Or.inr (h1 ▸ he)
      · rintro (h | h)
        · exact ⟨(u.val, v.val), h, rfl⟩
        · exact ⟨(v.val, u.val), h, Sym2.eq_swap⟩
    have hFfin_card : F_fin.card = F.length := by
      rw [← List.toFinset_card_of_nodup hndF]
      refine (Finset.card_bij
        (fun e he =>
          let h := (validCanonEdges_iff n2 F).mp hvF e (List.mem_toFinset.mp he)
          s((⟨e.1, lt_trans h.1 h.2⟩ : Fin n2), ⟨e.2, h.2⟩))
        (fun e he => (hmem_Ffin _ _).mpr (Or.inl (List.mem_toFinset.mp he)))
        (fun e1 h1 e2 h2 heq => by
          have hv1 := (validCanonEdges_iff n2 F).mp hvF e1 (List.mem_toFinset.mp h1)
          have hv2 := (validCanonEdges_iff n2 F).mp hvF e2 (List.mem_toFinset.mp h2)
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
          · have hfst := congrArg Fin.val ha; have hsnd := congrArg Fin.val hb
            dsimp only at hfst hsnd; omega)
        (fun e he => by
          induction e using Sym2.ind with | _ u v =>
          rcases (hmem_Ffin u v).mp he with h | h
          · exact ⟨(u.val, v.val), List.mem_toFinset.mpr h, rfl⟩
          · exact ⟨(v.val, u.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩)).symm
    have hFfin_ne : F_fin.Nonempty := Finset.card_pos.mp (by omega)
    have hdel_eq : (canonGraph n2 E2).deleteEdges (F_fin : Set (Sym2 (Fin n2))) =
        canonGraph n2 T := by
      ext u v
      rw [SimpleGraph.deleteEdges_adj, canonGraph_adj_iff, canonGraph_adj_iff]
      simp only [Finset.mem_coe, hmem_Ffin]
      constructor
      · rintro ⟨⟨hne, h | h⟩, hnot⟩
        · exact ⟨hne, Or.inl ((hcov _ h).resolve_right fun hF' => hnot (Or.inl hF'))⟩
        · exact ⟨hne, Or.inr ((hcov _ h).resolve_right fun hF' => hnot (Or.inr hF'))⟩
      · rintro ⟨hne, h | h⟩
        · refine ⟨⟨hne, Or.inl (hTin _ h)⟩, fun hF' => ?_⟩
          rcases hF' with hF1 | hF2
          · exact hdisj _ h hF1
          · have h1 := (validCanonEdges_iff n2 T).mp hvT _ h
            have h2 := (validCanonEdges_iff n2 F).mp hvF _ hF2
            omega
        · refine ⟨⟨hne, Or.inr (hTin _ h)⟩, fun hF' => ?_⟩
          rcases hF' with hF1 | hF2
          · have h1 := (validCanonEdges_iff n2 T).mp hvT _ h
            have h2 := (validCanonEdges_iff n2 F).mp hvF _ hF1
            omega
          · exact hdisj _ h hF2
    have hFfin_is : IsFeedbackEdgeSet (canonGraph n2 E2) (F_fin : Set (Sym2 (Fin n2))) := by
      refine (isFeedbackEdgeSet_iff _ _).mpr ⟨fun e he => ?_, by rw [hdel_eq]; exact hacyc⟩
      induction e using Sym2.ind with | _ u v =>
      rcases (hmem_Ffin u v).mp (Finset.mem_coe.mp he) with h | h
      · have hv1 := (validCanonEdges_iff n2 F).mp hvF _ h
        exact (canonGraph_adj_iff n2 E2 u v).mpr
          ⟨fun hEq => Nat.ne_of_lt hv1.1 (congrArg Fin.val hEq), Or.inl (hFin _ h)⟩
      · have hv1 := (validCanonEdges_iff n2 F).mp hvF _ h
        exact (canonGraph_adj_iff n2 E2 u v).mpr
          ⟨fun hEq => Nat.ne_of_lt hv1.1 (congrArg Fin.val hEq.symm), Or.inr (hFin _ h)⟩
    have hdeg_eq : ∀ u : Fin n2,
        ((canonGraph n2 E2).deleteEdges (F_fin : Set (Sym2 (Fin n2)))).degree u =
          (canonGraph n2 T).degree u := by
      intro u
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1; ext w
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, hdel_eq]
    let S := specialVerts (canonGraph n2 E2) F_fin
    have hsp_iff : ∀ u : Fin n2, isSpecialVert n2 T F u.val = true ↔ u ∈ S := by
      intro u
      rw [mem_specialVerts_iff, mem_fEndpts_iff, hdeg_eq, isSpecialVert_eq_true_iff,
        isFEndpt_eq_true_iff, length_edgeListNbrs_eq_degree]
      constructor
      · rintro (⟨e, he, h1 | h2⟩ | hdeg)
        · left
          have hve := (validCanonEdges_iff n2 F).mp hvF e he
          exact ⟨s((⟨e.1, lt_trans hve.1 hve.2⟩ : Fin n2), ⟨e.2, hve.2⟩),
            (hmem_Ffin _ _).mpr (Or.inl he),
            Sym2.mem_iff.mpr (Or.inl (Fin.ext h1.symm))⟩
        · left
          have hve := (validCanonEdges_iff n2 F).mp hvF e he
          exact ⟨s((⟨e.1, lt_trans hve.1 hve.2⟩ : Fin n2), ⟨e.2, hve.2⟩),
            (hmem_Ffin _ _).mpr (Or.inl he),
            Sym2.mem_iff.mpr (Or.inr (Fin.ext h2.symm))⟩
        · exact Or.inr hdeg
      · rintro (⟨e, he, hue⟩ | hdeg)
        · left
          induction e using Sym2.ind with | _ a b =>
          rcases (hmem_Ffin a b).mp he with h | h
          · rcases Sym2.mem_iff.mp hue with h1 | h1
            · exact ⟨(a.val, b.val), h, Or.inl (congrArg Fin.val h1.symm)⟩
            · exact ⟨(a.val, b.val), h, Or.inr (congrArg Fin.val h1.symm)⟩
          · rcases Sym2.mem_iff.mp hue with h1 | h1
            · exact ⟨(b.val, a.val), h, Or.inr (congrArg Fin.val h1.symm)⟩
            · exact ⟨(b.val, a.val), h, Or.inl (congrArg Fin.val h1.symm)⟩
        · exact Or.inr hdeg
    have hdeg2 : ∀ v : Fin n2, v ∉ S → (canonGraph n2 T).degree v = 2 := fun v hv => by
      rw [← hdeg_eq]; exact degree_eq_two_of_not_mem_specialVerts hmin2 hv
    let D₀ : ForestPathDecomp (canonGraph n2 T) S :=
      Classical.choice (exists_forestPathDecomp (canonGraph n2 T) hacyc S hdeg2)
    obtain ⟨D', hD'_mono, hcut_eq, hkept_mem⟩ :=
      exists_aligned_forestPathDecomp hsp_iff hdeg2 D₀ F.length
    rw [← hFfin_card] at hcut_eq hkept_mem
    set ps := sortPathsByLen (rawPaths n2 T F)
    set i₀ := fenCutoff F_fin.card D'.len
    set V_s := fenShortVerts D' i₀
    have hKV_eq : feKernelVerts inst =
        (keptIdxList n2 T F ps (cutoffList F.length ps)).map fun idx => V2.getD idx 0 :=
      feKernelVerts_of_not_isEmpty inst (Bool.eq_false_iff.mpr hFempty)
    have hKV_nd : (feKernelVerts inst).Nodup := by
      rw [hKV_eq]
      refine List.Nodup.map_on (fun a ha b hb heq => ?_) (List.nodup_range.filter _)
      have ha_lt : a < n2 := List.mem_range.mp (List.mem_of_mem_filter ha)
      have hb_lt : b < n2 := List.mem_range.mp (List.mem_of_mem_filter hb)
      rw [List.getD_eq_getElem V2 0 ha_lt, List.getD_eq_getElem V2 0 hb_lt] at heq
      exact (List.Nodup.getElem_inj_iff hV2_nd).mp heq
    have hKV_sub : ∀ u ∈ feKernelVerts inst, u ∈ inst.graph.vertices := by
      intro u hu
      rw [hKV_eq] at hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hu
      have hlt : idx < n2 := List.mem_range.mp (List.mem_of_mem_filter hidx)
      rw [List.getD_eq_getElem V2 0 hlt]
      exact hV2_sub _ (List.getElem_mem hlt)
    let eIso : (canonGraph n2 E2).induce (V_s : Set (Fin n2)) ≃g
        inst.graph.induced.induce {v | v.1 ∈ feKernelVerts inst} :=
      { toFun := fun x =>
          have hx_mem : x.1.val ∈ keptIdxList n2 T F ps (cutoffList F.length ps) := by
            rw [← hFfin_card]; exact (hkept_mem x.1).mpr x.2
          have hx_KV : V2[x.1.val] ∈ feKernelVerts inst := by
            rw [hKV_eq]
            exact List.mem_map.mpr ⟨x.1.val, hx_mem, List.getD_eq_getElem V2 0 x.1.isLt⟩
          ⟨(iso2 x.1).1, hx_KV⟩
        invFun := fun y =>
          have hy_V2 : y.1.1 ∈ V2 := by
            have hy : y.1.1 ∈ (keptIdxList n2 T F ps (cutoffList F.length ps)).map
                fun idx => V2.getD idx 0 := hKV_eq ▸ y.2
            obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hy
            have hlt : idx < n2 := List.mem_range.mp (List.mem_of_mem_filter hidx)
            rw [List.getD_eq_getElem V2 0 hlt] at hEq
            exact hEq ▸ List.getElem_mem hlt
          let idx : Fin n2 := ⟨V2.idxOf y.1.1, List.idxOf_lt_length_of_mem hy_V2⟩
          ⟨idx, (hkept_mem idx).mp (by
            rw [hFfin_card]
            have hy : y.1.1 ∈ (keptIdxList n2 T F ps (cutoffList F.length ps)).map
                fun idx => V2.getD idx 0 := hKV_eq ▸ y.2
            obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hy
            have hlt : k < n2 := List.mem_range.mp (List.mem_of_mem_filter hk)
            rw [List.getD_eq_getElem V2 0 hlt] at hEq
            have hk_eq : idx.val = k := by
              dsimp only [idx]; rw [← hEq]; exact List.Nodup.idxOf_getElem hV2_nd k hlt
            exact hk_eq ▸ hk)⟩
        left_inv := fun x =>
          Subtype.ext (Fin.ext (List.Nodup.idxOf_getElem hV2_nd x.1.val x.1.isLt))
        right_inv := fun y => by
          have hy_V2 : y.1.1 ∈ V2 := by
            have hy : y.1.1 ∈ (keptIdxList n2 T F ps (cutoffList F.length ps)).map
                fun idx => V2.getD idx 0 := hKV_eq ▸ y.2
            obtain ⟨idx, hidx, hEq⟩ := List.mem_map.mp hy
            have hlt : idx < n2 := List.mem_range.mp (List.mem_of_mem_filter hidx)
            rw [List.getD_eq_getElem V2 0 hlt] at hEq
            exact hEq ▸ List.getElem_mem hlt
          exact Subtype.ext (Subtype.ext
            (List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_V2)))
        map_rel_iff' := fun {a b} => iso2.map_rel_iff }
    have htr_del := eq_transport_fe hdel_eq D' F_fin.card hD'_mono
    let hD_del : ForestPathDecomp ((canonGraph n2 E2).deleteEdges (F_fin : Set _)) S :=
      hdel_eq ▸ D'
    have hmono_del : Monotone hD_del.len := htr_del.1
    have hD_del_verts : fenShortVerts hD_del (fenCutoff F_fin.card hD_del.len) = V_s := htr_del.2.1
    have hD_del_sum : fenShortEdgeSum F_fin.card hD_del.len (fenCutoff F_fin.card hD_del.len) =
        fenShortEdgeSum F_fin.card D'.len i₀ := htr_del.2.2
    have hmem_iff : feKernel inst ∈ BRAC ↔ inst ∈ BRAC := by
      rw [feKernel_eq, rebuildKernelInstance_mem_iff inst hKV_nd hKV_sub]
      constructor
      · intro hK
        have hVs : HasBRACDrawing ((canonGraph n2 E2).induce (V_s : Set (Fin n2))) inst.b
            (fun e => inst.betaFn (Sym2.map Subtype.val
              (Sym2.map iso2 (Sym2.map Subtype.val e)))) := by
          have h1 := (hasBRACDrawing_iso_iff eIso (b := inst.b)
            (β := fun e => inst.betaFn (Sym2.map Subtype.val e))).mpr hK
          convert h1 using 1
          funext e; induction e using Sym2.ind with | _ x y => rfl
        have hfS : ∀ e ∈ F_fin, ∀ v ∈ e, v ∈ S := fun e he v hv =>
          (mem_specialVerts_iff _ _ v).mpr (Or.inl ((mem_fEndpts_iff F_fin v).mpr ⟨e, he, hv⟩))
        have hVs_del : HasBRACDrawing
            ((canonGraph n2 E2).induce
              (fenShortVerts hD_del (fenCutoff F_fin.card hD_del.len) : Set _))
            inst.b (fun e => inst.betaFn (Sym2.map Subtype.val
              (Sym2.map iso2 (Sym2.map Subtype.val e)))) := by
          rw [hD_del_verts]; exact hVs
        have hG2 : HasBRACDrawing (canonGraph n2 E2) inst.b
            (fun e => inst.betaFn (Sym2.map Subtype.val (Sym2.map iso2 e))) :=
          hasBRACDrawing_of_fenShort hFfin_ne hfS hD_del hmono_del hVs_del
        have hG' : HasBRACDrawing G' inst.b (fun e => inst.betaFn (Sym2.map Subtype.val e)) :=
          (hasBRACDrawing_iso_iff iso2 (b := inst.b)
            (β := fun e => inst.betaFn (Sym2.map Subtype.val e))).mp hG2
        rw [mem_BRAC_iff]
        exact (hasBRACDrawing_twoCore_iff (G := inst.graph.induced)).mp hG'
      · intro hinst
        rw [mem_BRAC_iff] at hinst
        exact hasBRACDrawing_induce hinst
    have hV_card : (feKernelVerts inst).length = V_s.card := by
      rw [hKV_eq, List.length_map]
      have hndK : (keptIdxList n2 T F ps (cutoffList F.length ps)).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hndK]
      refine Finset.card_bij
        (fun x hx => ⟨x, List.mem_range.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hx))⟩)
        (fun x hx => by
          have := List.mem_toFinset.mp hx
          rw [← hFfin_card] at this
          exact (hkept_mem _).mp this)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun u hu => ⟨u.val, List.mem_toFinset.mpr (by
          rw [← hFfin_card]; exact (hkept_mem u).mpr hu), Fin.eta u u.isLt⟩)
    have hE_card : numEdges (feKernel inst) =
        ((canonGraph n2 E2).induce (V_s : Set (Fin n2))).edgeFinset.card := by
      rw [numEdges_eq_card_edgeFinset]
      let isoFull : (feKernel inst).graph.induced ≃g
          (canonGraph n2 E2).induce (V_s : Set (Fin n2)) :=
        (rebuildKernelIso inst hKV_nd hKV_sub).trans eIso.symm
      refine Finset.card_bij (fun e _ => Sym2.map isoFull e)
        (fun e he => by
          induction e using Sym2.ind with | _ u v =>
          exact SimpleGraph.mem_edgeFinset.mpr
            (isoFull.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)))
        (fun _ _ _ _ h => Sym2.map.injective isoFull.injective h)
        (fun e he => by
          induction e using Sym2.ind with | _ u v =>
          refine ⟨s(isoFull.symm u, isoFull.symm v), SimpleGraph.mem_edgeFinset.mpr ?_, by simp⟩
          have : ((canonGraph n2 E2).induce (V_s : Set (Fin n2))).Adj
              (isoFull (isoFull.symm u)) (isoFull (isoFull.symm v)) := by
            simpa using SimpleGraph.mem_edgeFinset.mp he
          exact isoFull.map_rel_iff.mp this)
    have hp0 : 1 ≤ F_fin.card := by omega
    have hS_le : S.card ≤ 4 * F_fin.card - 2 :=
      card_specialVerts_le hmin2 hFfin_is hFfin_ne
    have hS_ne : S.Nonempty := by
      obtain ⟨e, he⟩ := hFfin_ne
      induction e using Sym2.ind with | _ u v =>
      exact ⟨u, (mem_specialVerts_iff _ _ u).mpr
        (Or.inl ((mem_fEndpts_iff F_fin u).mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩))⟩
    have hℓ_le : D'.numPaths ≤ 4 * F_fin.card - 3 := by
      have := D'.numPaths_le hS_ne; omega
    have hSum_le := fenShortEdgeSum_le hp0 hℓ_le D'.len
    have hVs_le : V_s.card ≤ S.card + fenShortEdgeSum F_fin.card D'.len i₀ :=
      card_fenShortVerts_le D' F_fin.card i₀
    have hEs_le : ((canonGraph n2 E2).induce (V_s : Set (Fin n2))).edgeFinset.card ≤
        fenShortEdgeSum F_fin.card D'.len i₀ := by
      have h1 := card_edgeFinset_fenShort_le hD_del hmono_del hp0
      have h2 : ((canonGraph n2 E2).induce (V_s : Set (Fin n2))).edgeFinset.card =
          (let _ : DecidableRel (canonGraph n2 E2).Adj := Classical.decRel _
           ((canonGraph n2 E2).induce
             (fenShortVerts hD_del
               (fenCutoff F_fin.card hD_del.len) : Set _)).edgeFinset.card) := by
        rw [hD_del_verts]
      rw [h2]
      exact h1.trans hD_del_sum.le
    have hbound1 : (feKernelVerts inst).length + numEdges (feKernel inst) ≤
        (36 * F_fin.card) ^ (4 * F_fin.card) := by
      rw [hV_card, hE_card]
      have harith := fen_kernel_size_arith hp0 hℓ_le hSum_le
      dsimp only [i₀] at hVs_le hEs_le
      omega
    have hmono_pow : (36 * F_fin.card) ^ (4 * F_fin.card) ≤
        (36 * feParam inst) ^ (4 * feParam inst) :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨hmem_iff, hbound1.trans hmono_pow⟩

/-- Exact decision equivalence for `feKernel`. -/
theorem feKernel_mem_iff (inst : BRACInstance) : feKernel inst ∈ BRAC ↔ inst ∈ BRAC :=
  (feKernel_spec inst).1

/-- Edge count bound `numEdges (feKernel inst) ≤ (36 * feParam inst) ^ (4 * feParam inst)`. -/
theorem numEdges_feKernel_le (inst : BRACInstance) :
    numEdges (feKernel inst) ≤ (36 * feParam inst) ^ (4 * feParam inst) :=
  (Nat.le_add_left _ _).trans (feKernel_spec inst).2

/-! ### 3. `IsKernelization`, `HasKernel`, `FPT`, and Corollary 1 (`main.tex:567`) -/

/-- Explicit kernel-size bound `g(k) = 100 * ((36 * k) ^ (4 * k) + 1) ^ 2` for `feKernel`. -/
@[expose] def feKernelSizeBound (k : ℕ) : ℕ :=
  100 * ((36 * k) ^ (4 * k) + 1) ^ 2

/-- `feKernel` is a genuine polynomial-time kernelization of `BRAC` parameterized by `feParam`. -/
theorem feKernel_isKernelization :
    IsKernelization encBRAC feParam BRAC feKernel feKernelSizeBound where
  polyTime := feKernel_polyTime
  mem_iff := feKernel_mem_iff
  length_le := fun inst => by
    have hsz := (feKernel_spec inst).2
    have hE : numEdges (feKernel inst) = (kernelEdges inst.graph (feKernelVerts inst)).length :=
      numEdges_rebuildKernelInstance inst (feKernelVerts inst)
    have hlen := length_encBRAC_rebuildKernelInstance_le inst (feKernelVerts inst)
    change (encBRAC (rebuildKernelInstance inst (feKernelVerts inst))).length ≤
      100 * ((36 * feParam inst) ^ (4 * feParam inst) + 1) ^ 2
    have hle1 :
        (feKernelVerts inst).length + (kernelEdges inst.graph (feKernelVerts inst)).length + 1 ≤
        (36 * feParam inst) ^ (4 * feParam inst) + 1 := by
      omega
    exact hlen.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hle1 2))
  parameter_le := fun inst => by
    have hfe : feParam (feKernel inst) ≤ numEdges (feKernel inst) := by
      rw [feParam_eq, numEdges_eq_card_edgeFinset]
      exact feedbackEdgeNum_le_card_edgeFinset _
    have hE := numEdges_feKernel_le inst
    unfold feKernelSizeBound
    have h1 : (36 * feParam inst) ^ (4 * feParam inst) ≤
        ((36 * feParam inst) ^ (4 * feParam inst) + 1) ^ 2 := by
      nlinarith
    omega

/-- `BRAC` admits a kernel parameterized by the feedback edge number `fe(G)`. -/
theorem brac_hasKernel_fe : HasKernel encBRAC feParam BRAC :=
  ⟨feKernel, feKernelSizeBound, feKernel_isKernelization⟩

/-- `BRAC` belongs to `FPT` parameterized by the feedback edge number `fe(G)`. -/
theorem brac_mem_FPT_fe : BRAC ∈ FPT encBRAC feParam := by
  obtain ⟨_, hDTIME⟩ := brac_mem_DTIME
  exact brac_hasKernel_fe.mem_FPT hDTIME

private theorem decidableInTimeO_of_bracKernel_fe {k : BRACInstance → BRACInstance}
    (hk_pt : ComputableInPolyTime k encBRAC encBRAC)
    (hk_iff : ∀ inst, k inst ∈ BRAC ↔ inst ∈ BRAC) :
    ∃ C₀ d : ℕ, 1 ≤ C₀ ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (2 : ℝ) ^ (C₀ * bracPadExp (k inst)) + ((encBRAC inst).length + 1 : ℝ) ^ d :=
  decidableInTimeO_of_polyTime_with_expPad
    (decideBRACPadded_computableInPolyTime.comp
      ((hk_pt.comp (ComputableInPolyTime.fst encBRAC encBits)).prod
        (ComputableInPolyTime.snd encBRAC encBits)))
    (bracPadExp_polyTime hk_pt) fun inst => by
      dsimp only [Function.comp_apply]
      rw [← hk_iff inst]
      exact (decideBRACPadded_eq_true_iff (k inst)
        (expPad (bracPadExp (k inst))) (by rw [expPad_length])).symm

private theorem fe_exp_bound (k m C₀ : ℕ) (hm : m ≤ (36 * k) ^ (4 * k)) :
    C₀ * (1020 * (max 1 m) ^ 2 + 10) ≤
      (max 2 k) ^ ((60 + Nat.size (1030 * C₀)) * max 1 k) := by
  set K := max 2 k
  set K1 := max 1 k
  set C := 60 + Nat.size (1030 * C₀)
  have hK2 : 2 ≤ K := le_max_left 2 k
  have hK1 : 1 ≤ K1 := le_max_left 1 k
  have hk_le_K : k ≤ K := le_max_right 2 k
  have hk_le_K1 : k ≤ K1 := le_max_right 1 k
  have hK_le_pow : 36 * k ≤ K ^ 7 := by
    have h36 : 36 ≤ K ^ 6 := le_trans (by decide : 36 ≤ 2 ^ 6) (Nat.pow_le_pow_left hK2 6)
    calc 36 * k ≤ K ^ 6 * K := Nat.mul_le_mul h36 hk_le_K
      _ = K ^ 7 := by ring
  have hE_le : max 1 m ≤ K ^ (28 * K1) := by
    have h1 : 1 ≤ K ^ (28 * K1) := Nat.one_le_pow _ _ (by omega)
    have h2 : m ≤ K ^ (28 * K1) := by
      calc m ≤ (36 * k) ^ (4 * k) := hm
        _ ≤ (K ^ 7) ^ (4 * k) := Nat.pow_le_pow_left hK_le_pow _
        _ = K ^ (28 * k) := by rw [← pow_mul]; congr 1; ring
        _ ≤ K ^ (28 * K1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact max_le h1 h2
  have hC0_pow : 1030 * C₀ ≤ K ^ (Nat.size (1030 * C₀)) :=
    (Nat.lt_size_self (1030 * C₀)).le.trans (Nat.pow_le_pow_left hK2 _)
  have h1 : 1 ≤ (max 1 m) ^ 2 :=
    Nat.one_le_pow 2 _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have h2 : C₀ * (1020 * (max 1 m) ^ 2 + 10) ≤ (1030 * C₀) * (max 1 m) ^ 2 := by nlinarith
  have h3 : (max 1 m) ^ 2 ≤ K ^ (56 * K1) := by
    calc (max 1 m) ^ 2 ≤ (K ^ (28 * K1)) ^ 2 := Nat.pow_le_pow_left hE_le 2
      _ = K ^ (56 * K1) := by rw [← pow_mul]; congr 1; ring
  calc C₀ * (1020 * (max 1 m) ^ 2 + 10)
      ≤ (1030 * C₀) * (max 1 m) ^ 2 := h2
    _ ≤ K ^ (Nat.size (1030 * C₀)) * K ^ (56 * K1) := Nat.mul_le_mul hC0_pow h3
    _ = K ^ (Nat.size (1030 * C₀) + 56 * K1) := (pow_add _ _ _).symm
    _ ≤ K ^ (C * K1) := Nat.pow_le_pow_right (by omega) (by dsimp only [C]; nlinarith)

private theorem bracPadExp_eq_fe (x : BRACInstance) :
    bracPadExp x = 1020 * (max 1 (numEdges x)) ^ 2 + 10 := rfl

/-- **Corollary 1 (`main.tex:567`)**: `BRAC` is fixed-parameter tractable parameterized by `fe(G)`,
and in particular decidable on multi-tape Turing machines in time
`2 ^ (fe(G) ^ O(fe(G))) + poly(|enc|)`. -/
theorem brac_decidableInTimeO_fe :
    ∃ (C d : ℕ), 1 ≤ C ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (2 : ℝ) ^ ((max 2 (feParam inst)) ^ (C * max 1 (feParam inst))) +
          ((encBRAC inst).length + 1 : ℝ) ^ d := by
  obtain ⟨C₀, d, _, hdec⟩ :=
    decidableInTimeO_of_bracKernel_fe feKernel_polyTime feKernel_mem_iff
  refine ⟨60 + Nat.size (1030 * C₀), d, by omega,
    hdec.mono 1 (fun inst => ?_) (fun _ => by positivity)⟩
  have hpow : (2 : ℝ) ^ (C₀ * bracPadExp (feKernel inst)) ≤
      (2 : ℝ) ^ ((max 2 (feParam inst)) ^
        ((60 + Nat.size (1030 * C₀)) * max 1 (feParam inst))) := by
    rw [bracPadExp_eq_fe]
    exact pow_le_pow_right₀ (by norm_num)
      (fe_exp_bound (feParam inst) (numEdges (feKernel inst)) C₀ (numEdges_feKernel_le inst))
  simp only [Nat.cast_one, one_mul]
  linarith

end Papers.arxiv_2308_10600
