module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWSpec

/-!
# Appendix C (Part 1c): Validity, Edge Uniqueness, and Incidence Structure of `zwCoreGraph`

This module proves that for any non-empty `CNF ℕ` with non-empty clauses, `zwCoreGraph Cs` is a
valid simple graph (`zwCoreGraph_valid`, `zwCoreGraph_nodup`), constructs the canonical edge-index
equivalence `zwEdgeFinEquiv : Fin (zwCoreEdges Cs).length ≃ ZWEdgeIdx Cs`, and begins the
vertex-incidence characterization (`incZWEdges_clause`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Incidence List Helpers and Tagged Edge Index `ZWEdgeIdx` -/

/-- List of edge indices in `edges` incident to vertex `u`. -/
@[expose]
def incEdgeIdxs (edges : List (ℕ × ℕ)) (u : ℕ) : List (Fin edges.length) :=
  (List.finRange edges.length).filter fun e ↦ (edges[e].1 == u) || (edges[e].2 == u)

lemma nodup_incEdgeIdxs (edges : List (ℕ × ℕ)) (u : ℕ) : (incEdgeIdxs edges u).Nodup :=
  (List.nodup_finRange edges.length).filter _

lemma mem_incEdgeIdxs_iff {edges : List (ℕ × ℕ)} {u : ℕ} {e : Fin edges.length} :
    e ∈ incEdgeIdxs edges u ↔ edges[e].1 = u ∨ edges[e].2 = u := by
  simp [incEdgeIdxs, List.mem_filter, List.mem_finRange]

private def appendEquiv {α : Type*} (l₁ l₂ : List α) :
    Fin (l₁ ++ l₂).length ≃ Fin l₁.length ⊕ Fin l₂.length where
  toFun i :=
    if h : i.1 < l₁.length then Sum.inl ⟨i.1, h⟩
    else Sum.inr ⟨i.1 - l₁.length,
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (List.length_append ▸ i.2)⟩
  invFun x := match x with
    | Sum.inl i => ⟨i.1, by rw [List.length_append]; omega⟩
    | Sum.inr j => ⟨l₁.length + j.1, by rw [List.length_append]; omega⟩
  left_inv i := by
    by_cases h : i.1 < l₁.length
    · ext; simp [h]
    · ext; simp [h]; omega
  right_inv x := by
    rcases x with i | j
    · simp [i.2]
    · have hnot : ¬(l₁.length + j.1 < l₁.length) := by omega
      simp [hnot]

private lemma appendEquiv_symm_inl_getElem {α : Type*} (l₁ l₂ : List α) (i : Fin l₁.length) :
    (l₁ ++ l₂)[((appendEquiv l₁ l₂).symm (Sum.inl i)).1]'(by
      exact ((appendEquiv l₁ l₂).symm (Sum.inl i)).2) = l₁[i.1]'i.2 := by
  change (l₁ ++ l₂)[i.1]'_ = l₁[i.1]'i.2
  exact List.getElem_append_left i.2

private lemma appendEquiv_symm_inr_getElem {α : Type*} (l₁ l₂ : List α) (j : Fin l₂.length) :
    (l₁ ++ l₂)[((appendEquiv l₁ l₂).symm (Sum.inr j)).1]'(by
      exact ((appendEquiv l₁ l₂).symm (Sum.inr j)).2) = l₂[j.1]'j.2 := by
  change (l₁ ++ l₂)[l₁.length + j.1]'_ = l₂[j.1]'j.2
  refine (List.getElem_append_right (Nat.le_add_right _ _)).trans ?_
  simp

private def finProdEquiv (n k : ℕ) : Fin (n * k) ≃ Fin n × Fin k where
  toFun p :=
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 (finCongr (Nat.mul_zero n) p)
      · exact hk
    (⟨p.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm n k ▸ p.2)⟩, ⟨p.1 % k, Nat.mod_lt _ hk⟩)
  invFun q :=
    ⟨q.1.1 * k + q.2.1, by
      calc q.1.1 * k + q.2.1 < q.1.1 * k + k := Nat.add_lt_add_left q.2.2 _
        _ = (q.1.1 + 1) * k := (Nat.succ_mul q.1.1 k).symm
        _ ≤ n * k := Nat.mul_le_mul_right k q.1.2⟩
  left_inv p := by ext; simp [Nat.div_add_mod']
  right_inv q := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2
    ext
    · simp [Nat.mul_comm q.1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt q.2.2]
    · simp [Nat.mod_eq_of_lt q.2.2]

private lemma length_flatMap_range_const {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = k) :
    ((List.range n).flatMap f).length = n * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi ↦ hlen i (Nat.lt_succ_of_lt hi)), hlen n (Nat.lt_succ_self n),
      Nat.succ_mul]

private lemma getElem_flatMap_range_const {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < n, (f i).length = k) (i r : ℕ) (hi : i < n) (hr : r < k)
    (hlt : i * k + r < ((List.range n).flatMap f).length) :
    ((List.range n).flatMap f)[i * k + r]'hlt =
      (f i)[r]'(by rw [hlen i hi]; exact hr) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hlt ⊢
    have hpre : ((List.range n).flatMap f).length = n * k :=
      length_flatMap_range_const n k f fun j hj ↦ hlen j (Nat.lt_succ_of_lt hj)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · have hlt' : i * k + r < ((List.range n).flatMap f).length := by
        rw [hpre]
        calc i * k + r < i * k + k := Nat.add_lt_add_left hr _
          _ = (i + 1) * k := (Nat.succ_mul i k).symm
          _ ≤ n * k := Nat.mul_le_mul_right k hi'
      rw [List.getElem_append_left hlt']
      exact ih (fun j hj ↦ hlen j (Nat.lt_succ_of_lt hj)) hi' hlt'
    · have hge : ((List.range i).flatMap f).length ≤ i * k + r := by
        rw [hpre]; omega
      rw [List.getElem_append_right hge]
      congr 1; omega

private def flatMapConstEquiv {α : Type*} (l : List α) (n k : ℕ) (f : ℕ → List α)
    (heq : l = (List.range n).flatMap f) (hlen : ∀ i < n, (f i).length = k) :
    Fin l.length ≃ Fin n × Fin k :=
  (finCongr ((congrArg List.length heq).trans (length_flatMap_range_const n k f hlen))).trans
    (finProdEquiv n k)

private def flatMap₂ConstEquiv {α : Type*} (l : List α) (n₁ n₂ k : ℕ) (f : ℕ → ℕ → List α)
    (heq : l = (List.range n₁).flatMap fun i ↦ (List.range n₂).flatMap fun j ↦ f i j)
    (hlen : ∀ i j, i < n₁ → j < n₂ → (f i j).length = k) :
    Fin l.length ≃ Fin n₁ × Fin n₂ × Fin k :=
  (finCongr ((congrArg List.length heq).trans (length_flatMap_range_const n₁ (n₂ * k) _
    fun i hi ↦ length_flatMap_range_const n₂ k (f i) fun j hj ↦ hlen i j hi hj))).trans
    ((finProdEquiv n₁ (n₂ * k)).trans (Equiv.prodCongr (Equiv.refl _) (finProdEquiv n₂ k)))

/-- Canonical tagged edge-index type for the `10` edge families of `zwCoreEdges Cs`. -/
inductive ZWEdgeIdx (Cs : CNF ℕ) : Type
  | e1 (e : Fin (zwFlatLits Cs).length)
  | e2 (idx : Fin (zwNegOccs (zwFlatLits Cs)).length)
  | e3 (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8)
  | e4 (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6)
  | e5 (d : Fin (zwNumZ2 (zwFlatLits Cs))) (s : Fin (zwFlatLits Cs).length)
  | e6 (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 4)
  | e7 (f : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length) (r : Fin 2)
  | e8 (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 4)
  | e9 (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 2)
  | e10 (r : Fin (if zwVpre Cs % 2 == 0 then 2 else 1))
  deriving DecidableEq

/-- Explicit edge endpoints corresponding to each `ZWEdgeIdx Cs`. -/
@[expose]
def zwEdgeEval (Cs : CNF ℕ) : ZWEdgeIdx Cs → ℕ × ℕ
  | .e1 e =>
      let lits := zwFlatLits Cs
      (zwClauseOf Cs e.1,
        if (lits.getD e.1 (0, false)).2 then zwVarPort Cs e.1
        else zwBaseNeg Cs + zwFilterIdx (zwNegOccs lits) e.1)
  | .e2 idx =>
      (zwBaseNeg Cs + idx.1, zwVarPort Cs ((zwNegOccs (zwFlatLits Cs)).getD idx.1 0))
  | .e3 k r =>
      match r.1 with
      | 0 => (zwZ3V Cs k.1 0, zwZ3V Cs k.1 5)
      | 1 => (zwZ3V Cs k.1 1, zwZ3V Cs k.1 4)
      | 2 => (zwZ3V Cs k.1 2, zwZ3V Cs k.1 7)
      | 3 => (zwZ3V Cs k.1 3, zwZ3V Cs k.1 6)
      | 4 => (zwZ3V Cs k.1 4, zwZ3V Cs k.1 6)
      | 5 => (zwZ3V Cs k.1 4, zwZ3V Cs k.1 7)
      | 6 => (zwZ3V Cs k.1 5, zwZ3V Cs k.1 6)
      | _ => (zwZ3V Cs k.1 5, zwZ3V Cs k.1 7)
  | .e4 d s r =>
      match r.1 with
      | 0 => (zwDiagV Cs d.1 s.1 0, zwDiagV Cs d.1 s.1 2)
      | 1 => (zwDiagV Cs d.1 s.1 1, zwDiagV Cs d.1 s.1 3)
      | 2 => (zwDiagV Cs d.1 s.1 2, zwDiagV Cs d.1 s.1 3)
      | 3 => (zwDiagV Cs d.1 s.1 2, zwDiagV Cs d.1 s.1 5)
      | 4 => (zwDiagV Cs d.1 s.1 3, zwDiagV Cs d.1 s.1 4)
      | _ => (zwDiagV Cs d.1 s.1 4, zwDiagV Cs d.1 s.1 5)
  | .e5 d s => (zwDiagV Cs d.1 s.1 1, zwDiagV Cs d.1 (s.1 + 1) 0)
  | .e6 k r =>
      let lits := zwFlatLits Cs
      let nOne := (zwOneOccs lits).length
      match r.1 with
      | 0 => (zwZ3V Cs k.1 2, zwDiagV Cs (nOne + 2 * k.1) 0 0)
      | 1 => (zwZ3V Cs k.1 6, zwDiagV Cs (nOne + 2 * k.1) lits.length 1)
      | 2 => (zwZ3V Cs k.1 3, zwDiagV Cs (nOne + 2 * k.1 + 1) 0 0)
      | _ => (zwZ3V Cs k.1 7, zwDiagV Cs (nOne + 2 * k.1 + 1) lits.length 1)
  | .e7 f r =>
      let lits := zwFlatLits Cs
      let nonFirst := zwNonFirstOccs lits
      let e := (zwTwoPlusOccs lits).getD f.1 0
      let ePrev := (zwPrevOccs lits e).reverse.getD 0 0
      let dF := (zwOneOccs lits).length + 2 * nonFirst.length + f.1
      match r.1 with
      | 0 => (zwZ3V Cs (zwFilterIdx nonFirst ePrev) 1, zwDiagV Cs dF 0 0)
      | _ => (zwZ3V Cs (zwFilterIdx nonFirst e) 0, zwDiagV Cs dF lits.length 1)
  | .e8 j r =>
      match r.1 with
      | 0 => (zwMergeV Cs j.1 0, zwMergeV Cs j.1 2)
      | 1 => (zwMergeV Cs j.1 0, zwMergeV Cs j.1 3)
      | 2 => (zwMergeV Cs j.1 2, zwMergeV Cs j.1 3)
      | _ => (zwMergeV Cs j.1 1, zwMergeV Cs j.1 2)
  | .e9 j r =>
      match r.1 with
      | 0 =>
          ((if j.1 = 0 then (zwZ1Ports Cs).getD 0 0 else zwMergeV Cs (j.1 - 1) 3),
            zwMergeV Cs j.1 0)
      | _ => ((zwZ1Ports Cs).getD (j.1 + 1) 0, zwMergeV Cs j.1 1)
  | .e10 r =>
      match r.1 with
      | 0 => (zwFinalZVert Cs, zwVpre Cs)
      | _ => (zwVpre Cs, zwVpre Cs + 1)

lemma zwEdgeEval_e1 (Cs : CNF ℕ) (e : Fin (zwFlatLits Cs).length) :
    zwEdgeEval Cs (.e1 e) =
      (zwClauseOf Cs e.1,
        if ((zwFlatLits Cs).getD e.1 (0, false)).2 then zwVarPort Cs e.1
        else zwBaseNeg Cs + zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e.1) := rfl

lemma zwEdgeEval_e2 (Cs : CNF ℕ) (idx : Fin (zwNegOccs (zwFlatLits Cs)).length) :
    zwEdgeEval Cs (.e2 idx) =
      (zwBaseNeg Cs + idx.1, zwVarPort Cs ((zwNegOccs (zwFlatLits Cs)).getD idx.1 0)) := rfl

lemma zwEdgeEval_e3 (Cs : CNF ℕ) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 8) :
    zwEdgeEval Cs (.e3 k r) =
      match r.1 with
      | 0 => (zwZ3V Cs k.1 0, zwZ3V Cs k.1 5)
      | 1 => (zwZ3V Cs k.1 1, zwZ3V Cs k.1 4)
      | 2 => (zwZ3V Cs k.1 2, zwZ3V Cs k.1 7)
      | 3 => (zwZ3V Cs k.1 3, zwZ3V Cs k.1 6)
      | 4 => (zwZ3V Cs k.1 4, zwZ3V Cs k.1 6)
      | 5 => (zwZ3V Cs k.1 4, zwZ3V Cs k.1 7)
      | 6 => (zwZ3V Cs k.1 5, zwZ3V Cs k.1 6)
      | _ => (zwZ3V Cs k.1 5, zwZ3V Cs k.1 7) := rfl

lemma zwEdgeEval_e4 (Cs : CNF ℕ) (d : Fin (zwNumZ2 (zwFlatLits Cs)))
    (s : Fin ((zwFlatLits Cs).length + 1)) (r : Fin 6) :
    zwEdgeEval Cs (.e4 d s r) =
      match r.1 with
      | 0 => (zwDiagV Cs d.1 s.1 0, zwDiagV Cs d.1 s.1 2)
      | 1 => (zwDiagV Cs d.1 s.1 1, zwDiagV Cs d.1 s.1 3)
      | 2 => (zwDiagV Cs d.1 s.1 2, zwDiagV Cs d.1 s.1 3)
      | 3 => (zwDiagV Cs d.1 s.1 2, zwDiagV Cs d.1 s.1 5)
      | 4 => (zwDiagV Cs d.1 s.1 3, zwDiagV Cs d.1 s.1 4)
      | _ => (zwDiagV Cs d.1 s.1 4, zwDiagV Cs d.1 s.1 5) := rfl

lemma zwEdgeEval_e5 (Cs : CNF ℕ) (d : Fin (zwNumZ2 (zwFlatLits Cs)))
    (s : Fin (zwFlatLits Cs).length) :
    zwEdgeEval Cs (.e5 d s) = (zwDiagV Cs d.1 s.1 1, zwDiagV Cs d.1 (s.1 + 1) 0) := rfl

lemma zwEdgeEval_e6 (Cs : CNF ℕ) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) (r : Fin 4) :
    zwEdgeEval Cs (.e6 k r) =
      let lits := zwFlatLits Cs
      let nOne := (zwOneOccs lits).length
      match r.1 with
      | 0 => (zwZ3V Cs k.1 2, zwDiagV Cs (nOne + 2 * k.1) 0 0)
      | 1 => (zwZ3V Cs k.1 6, zwDiagV Cs (nOne + 2 * k.1) lits.length 1)
      | 2 => (zwZ3V Cs k.1 3, zwDiagV Cs (nOne + 2 * k.1 + 1) 0 0)
      | _ => (zwZ3V Cs k.1 7, zwDiagV Cs (nOne + 2 * k.1 + 1) lits.length 1) := rfl

lemma zwEdgeEval_e7 (Cs : CNF ℕ) (f : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length) (r : Fin 2) :
    zwEdgeEval Cs (.e7 f r) =
      let lits := zwFlatLits Cs
      let nonFirst := zwNonFirstOccs lits
      let e := (zwTwoPlusOccs lits).getD f.1 0
      let ePrev := (zwPrevOccs lits e).reverse.getD 0 0
      let dF := (zwOneOccs lits).length + 2 * nonFirst.length + f.1
      match r.1 with
      | 0 => (zwZ3V Cs (zwFilterIdx nonFirst ePrev) 1, zwDiagV Cs dF 0 0)
      | _ => (zwZ3V Cs (zwFilterIdx nonFirst e) 0, zwDiagV Cs dF lits.length 1) := rfl

lemma zwEdgeEval_e8 (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 4) :
    zwEdgeEval Cs (.e8 j r) =
      match r.1 with
      | 0 => (zwMergeV Cs j.1 0, zwMergeV Cs j.1 2)
      | 1 => (zwMergeV Cs j.1 0, zwMergeV Cs j.1 3)
      | 2 => (zwMergeV Cs j.1 2, zwMergeV Cs j.1 3)
      | _ => (zwMergeV Cs j.1 1, zwMergeV Cs j.1 2) := rfl

lemma zwEdgeEval_e9 (Cs : CNF ℕ) (j : Fin ((zwFlatLits Cs).length - 1)) (r : Fin 2) :
    zwEdgeEval Cs (.e9 j r) =
      match r.1 with
      | 0 =>
          ((if j.1 = 0 then (zwZ1Ports Cs).getD 0 0 else zwMergeV Cs (j.1 - 1) 3),
            zwMergeV Cs j.1 0)
      | _ => ((zwZ1Ports Cs).getD (j.1 + 1) 0, zwMergeV Cs j.1 1) := rfl

lemma zwEdgeEval_e10 (Cs : CNF ℕ) (r : Fin (if zwVpre Cs % 2 == 0 then 2 else 1)) :
    zwEdgeEval Cs (.e10 r) =
      match r.1 with
      | 0 => (zwFinalZVert Cs, zwVpre Cs)
      | _ => (zwVpre Cs, zwVpre Cs + 1) := rfl

/-- Disjoint-union index type matching all `10` edge blocks of `zwCoreEdges Cs`. -/
abbrev ZWEdgeSum (Cs : CNF ℕ) :=
  Fin (zwFlatLits Cs).length ⊕
  Fin (zwNegOccs (zwFlatLits Cs)).length ⊕
  (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 8) ⊕
  (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin ((zwFlatLits Cs).length + 1) × Fin 6) ⊕
  (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin (zwFlatLits Cs).length) ⊕
  (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 4) ⊕
  (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
  (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
  (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕
  Fin (if zwVpre Cs % 2 == 0 then 2 else 1)

/-- Equivalence between `ZWEdgeSum Cs` and `ZWEdgeIdx Cs`. -/
def zwEdgeSumEquiv (Cs : CNF ℕ) : ZWEdgeSum Cs ≃ ZWEdgeIdx Cs where
  toFun s := match s with
    | .inl e => .e1 e
    | .inr (.inl idx) => .e2 idx
    | .inr (.inr (.inl (k, r))) => .e3 k r
    | .inr (.inr (.inr (.inl (d, s, r)))) => .e4 d s r
    | .inr (.inr (.inr (.inr (.inl (d, s))))) => .e5 d s
    | .inr (.inr (.inr (.inr (.inr (.inl (k, r)))))) => .e6 k r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (f, r))))))) => .e7 f r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, r)))))))) => .e8 j r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, r))))))))) => .e9 j r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))))) => .e10 r
  invFun x := match x with
    | .e1 e => .inl e
    | .e2 idx => .inr (.inl idx)
    | .e3 k r => .inr (.inr (.inl (k, r)))
    | .e4 d s r => .inr (.inr (.inr (.inl (d, s, r))))
    | .e5 d s => .inr (.inr (.inr (.inr (.inl (d, s)))))
    | .e6 k r => .inr (.inr (.inr (.inr (.inr (.inl (k, r))))))
    | .e7 f r => .inr (.inr (.inr (.inr (.inr (.inr (.inl (f, r)))))))
    | .e8 j r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, r))))))))
    | .e9 j r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, r)))))))))
    | .e10 r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))))
  left_inv s := by
    rcases s with e | idx | ⟨k, r⟩ | ⟨d, s, r⟩ | ⟨d, s⟩ | ⟨k, r⟩ | ⟨f, r⟩ |
      ⟨j, r⟩ | ⟨j, r⟩ | r <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeZWEdgeIdx (Cs : CNF ℕ) : Fintype (ZWEdgeIdx Cs) :=
  Fintype.ofEquiv (ZWEdgeSum Cs) (zwEdgeSumEquiv Cs)

private def zwE1 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  (List.range lits.length).map fun e ↦
    (zwClauseOf Cs e,
      if (lits.getD e (0, false)).2 then zwVarPort Cs e
      else zwBaseNeg Cs + zwFilterIdx (zwNegOccs lits) e)

private def zwE2 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  let negOccs := zwNegOccs lits
  (List.range negOccs.length).map fun idx ↦
    (zwBaseNeg Cs + idx, zwVarPort Cs (negOccs.getD idx 0))

private def zwE3Block (Cs : CNF ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  [(zwZ3V Cs k 0, zwZ3V Cs k 5), (zwZ3V Cs k 1, zwZ3V Cs k 4),
   (zwZ3V Cs k 2, zwZ3V Cs k 7), (zwZ3V Cs k 3, zwZ3V Cs k 6),
   (zwZ3V Cs k 4, zwZ3V Cs k 6), (zwZ3V Cs k 4, zwZ3V Cs k 7),
   (zwZ3V Cs k 5, zwZ3V Cs k 6), (zwZ3V Cs k 5, zwZ3V Cs k 7)]

private def zwE3 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range (zwNonFirstOccs (zwFlatLits Cs)).length).flatMap fun k ↦ zwE3Block Cs k

private def zwE4Step (Cs : CNF ℕ) (d s : ℕ) : List (ℕ × ℕ) :=
  [(zwDiagV Cs d s 0, zwDiagV Cs d s 2), (zwDiagV Cs d s 1, zwDiagV Cs d s 3),
   (zwDiagV Cs d s 2, zwDiagV Cs d s 3), (zwDiagV Cs d s 2, zwDiagV Cs d s 5),
   (zwDiagV Cs d s 3, zwDiagV Cs d s 4), (zwDiagV Cs d s 4, zwDiagV Cs d s 5)]

private def zwE4 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  (List.range (zwNumZ2 lits)).flatMap fun d ↦
    (List.range (lits.length + 1)).flatMap fun s ↦ zwE4Step Cs d s

private def zwE5 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  (List.range (zwNumZ2 lits)).flatMap fun d ↦
    (List.range lits.length).map fun s ↦ (zwDiagV Cs d s 1, zwDiagV Cs d (s + 1) 0)

private def zwE6Block (Cs : CNF ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  let nOne := (zwOneOccs lits).length
  [(zwZ3V Cs k 2, zwDiagV Cs (nOne + 2 * k) 0 0),
   (zwZ3V Cs k 6, zwDiagV Cs (nOne + 2 * k) lits.length 1),
   (zwZ3V Cs k 3, zwDiagV Cs (nOne + 2 * k + 1) 0 0),
   (zwZ3V Cs k 7, zwDiagV Cs (nOne + 2 * k + 1) lits.length 1)]

private def zwE6 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range (zwNonFirstOccs (zwFlatLits Cs)).length).flatMap fun k ↦ zwE6Block Cs k

private def zwE7Block (Cs : CNF ℕ) (f : ℕ) : List (ℕ × ℕ) :=
  let lits := zwFlatLits Cs
  let nonFirst := zwNonFirstOccs lits
  let twoPlus := zwTwoPlusOccs lits
  let e := twoPlus.getD f 0
  let ePrev := (zwPrevOccs lits e).reverse.getD 0 0
  let dF := (zwOneOccs lits).length + 2 * nonFirst.length + f
  [(zwZ3V Cs (zwFilterIdx nonFirst ePrev) 1, zwDiagV Cs dF 0 0),
   (zwZ3V Cs (zwFilterIdx nonFirst e) 0, zwDiagV Cs dF lits.length 1)]

private def zwE7 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range (zwTwoPlusOccs (zwFlatLits Cs)).length).flatMap fun f ↦ zwE7Block Cs f

private def zwE8Block (Cs : CNF ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  [(zwMergeV Cs j 0, zwMergeV Cs j 2), (zwMergeV Cs j 0, zwMergeV Cs j 3),
   (zwMergeV Cs j 2, zwMergeV Cs j 3), (zwMergeV Cs j 1, zwMergeV Cs j 2)]

private def zwE8 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range ((zwFlatLits Cs).length - 1)).flatMap fun j ↦ zwE8Block Cs j

private def zwE9Block (Cs : CNF ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  let z1s := zwZ1Ports Cs
  [((if j = 0 then z1s.getD 0 0 else zwMergeV Cs (j - 1) 3), zwMergeV Cs j 0),
   (z1s.getD (j + 1) 0, zwMergeV Cs j 1)]

private def zwE9 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range ((zwFlatLits Cs).length - 1)).flatMap fun j ↦ zwE9Block Cs j

private def zwE10 (Cs : CNF ℕ) : List (ℕ × ℕ) :=
  let vpre := zwVpre Cs
  let vz := zwFinalZVert Cs
  if vpre % 2 == 0 then [(vz, vpre), (vpre, vpre + 1)] else [(vz, vpre)]

private lemma zwCoreEdges_eq_append (Cs : CNF ℕ) :
    zwCoreEdges Cs =
      zwE1 Cs ++ (zwE2 Cs ++ (zwE3 Cs ++ (zwE4 Cs ++ (zwE5 Cs ++
        (zwE6 Cs ++ (zwE7 Cs ++ (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs)))))))) := by
  rw [zwCoreEdges_def]
  dsimp only [zwE1, zwE2, zwE3, zwE3Block, zwE4, zwE4Step, zwE5,
    zwE6, zwE6Block, zwE7, zwE7Block, zwE8, zwE8Block, zwE9, zwE9Block, zwE10]
  simp only [List.append_assoc]

private lemma zwE1_length (Cs : CNF ℕ) : (zwE1 Cs).length = (zwFlatLits Cs).length := by
  simp [zwE1]

private lemma zwE2_length (Cs : CNF ℕ) :
    (zwE2 Cs).length = (zwNegOccs (zwFlatLits Cs)).length := by
  simp [zwE2]

private lemma zwE10_length (Cs : CNF ℕ) :
    (zwE10 Cs).length = if zwVpre Cs % 2 == 0 then 2 else 1 := by
  dsimp only [zwE10]; split_ifs <;> rfl

private def zwTail9 (Cs : CNF ℕ) :
    Fin (zwE9 Cs ++ zwE10 Cs).length ≃
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE9 Cs) (zwE10 Cs)).trans (Equiv.sumCongr
    (flatMapConstEquiv (zwE9 Cs) _ 2 (zwE9Block Cs) rfl fun _ _ ↦ rfl)
    (finCongr (zwE10_length Cs)))

private def zwTail8 (Cs : CNF ℕ) :
    Fin (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs)).length ≃
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE8 Cs) _).trans (Equiv.sumCongr
    (flatMapConstEquiv (zwE8 Cs) _ 4 (zwE8Block Cs) rfl fun _ _ ↦ rfl) (zwTail9 Cs))

private def zwTail7 (Cs : CNF ℕ) :
    Fin (zwE7 Cs ++ (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs))).length ≃
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE7 Cs) _).trans (Equiv.sumCongr
    (flatMapConstEquiv (zwE7 Cs) _ 2 (zwE7Block Cs) rfl fun _ _ ↦ rfl) (zwTail8 Cs))

private def zwTail6 (Cs : CNF ℕ) :
    Fin (zwE6 Cs ++ (zwE7 Cs ++ (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs)))).length ≃
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 4) ⊕
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE6 Cs) _).trans (Equiv.sumCongr
    (flatMapConstEquiv (zwE6 Cs) _ 4 (zwE6Block Cs) rfl fun _ _ ↦ rfl) (zwTail7 Cs))

private def zwTail5 (Cs : CNF ℕ) :
    Fin (zwE5 Cs ++ (zwE6 Cs ++ (zwE7 Cs ++ (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs))))).length ≃
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin (zwFlatLits Cs).length) ⊕
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 4) ⊕
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE5 Cs) _).trans (Equiv.sumCongr
    (flatMapConstEquiv (zwE5 Cs) _ _ _ rfl fun _ _ ↦ by simp) (zwTail6 Cs))

private def zwTail4 (Cs : CNF ℕ) :
    Fin (zwE4 Cs ++ (zwE5 Cs ++ (zwE6 Cs ++ (zwE7 Cs ++
        (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs)))))).length ≃
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin ((zwFlatLits Cs).length + 1) × Fin 6) ⊕
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin (zwFlatLits Cs).length) ⊕
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 4) ⊕
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE4 Cs) _).trans (Equiv.sumCongr
    (flatMap₂ConstEquiv (zwE4 Cs) _ _ 6 (zwE4Step Cs) rfl fun _ _ _ _ ↦ rfl) (zwTail5 Cs))

private def zwTail3 (Cs : CNF ℕ) :
    Fin (zwE3 Cs ++ (zwE4 Cs ++ (zwE5 Cs ++ (zwE6 Cs ++ (zwE7 Cs ++
        (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs))))))).length ≃
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 8) ⊕
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin ((zwFlatLits Cs).length + 1) × Fin 6) ⊕
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin (zwFlatLits Cs).length) ⊕
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 4) ⊕
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE3 Cs) _).trans (Equiv.sumCongr
    (flatMapConstEquiv (zwE3 Cs) _ 8 (zwE3Block Cs) rfl fun _ _ ↦ rfl) (zwTail4 Cs))

private def zwTail2 (Cs : CNF ℕ) :
    Fin (zwE2 Cs ++ (zwE3 Cs ++ (zwE4 Cs ++ (zwE5 Cs ++ (zwE6 Cs ++ (zwE7 Cs ++
        (zwE8 Cs ++ (zwE9 Cs ++ zwE10 Cs)))))))).length ≃
      Fin (zwNegOccs (zwFlatLits Cs)).length ⊕
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 8) ⊕
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin ((zwFlatLits Cs).length + 1) × Fin 6) ⊕
      (Fin (zwNumZ2 (zwFlatLits Cs)) × Fin (zwFlatLits Cs).length) ⊕
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length × Fin 4) ⊕
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length × Fin 2) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 4) ⊕
      (Fin ((zwFlatLits Cs).length - 1) × Fin 2) ⊕ Fin (if zwVpre Cs % 2 == 0 then 2 else 1) :=
  (appendEquiv (zwE2 Cs) _).trans (Equiv.sumCongr (finCongr (zwE2_length Cs)) (zwTail3 Cs))

/-- Bijection between `Fin (zwCoreEdges Cs).length` and the tagged edge index `ZWEdgeIdx Cs`. -/
def zwEdgeFinEquiv (Cs : CNF ℕ) : Fin (zwCoreEdges Cs).length ≃ ZWEdgeIdx Cs :=
  ((finCongr (congrArg List.length (zwCoreEdges_eq_append Cs))).trans
    ((appendEquiv (zwE1 Cs) _).trans
      (Equiv.sumCongr (finCongr (zwE1_length Cs)) (zwTail2 Cs)))).trans
    (zwEdgeSumEquiv Cs)

private lemma list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : Fin l₁.length} {j : Fin l₂.length} (hij : i.1 = j.1) :
    l₁[i.1]'i.2 = l₂[j.1]'j.2 := by
  subst h; congr 1

private lemma getElem_append_add {α : Type*} (l₁ l₂ : List α) {m : ℕ} (hm : m < l₂.length) :
    (l₁ ++ l₂)[l₁.length + m]'(by rw [List.length_append]; omega) = l₂[m]'hm := by
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private lemma finCongr_symm_val {m n : ℕ} (h : m = n) (i : Fin n) :
    ((finCongr h).symm i).1 = i.1 := by subst h; rfl

private lemma appendEquiv_symm_inl_val {α : Type*} (l₁ l₂ : List α) (i : Fin l₁.length) :
    ((appendEquiv l₁ l₂).symm (.inl i)).1 = i.1 := rfl

private lemma appendEquiv_symm_inr_val {α : Type*} (l₁ l₂ : List α) (j : Fin l₂.length) :
    ((appendEquiv l₁ l₂).symm (.inr j)).1 = l₁.length + j.1 := rfl

private lemma sumCongr_symm_inl {α β γ δ : Type*} (e₁ : α ≃ β) (e₂ : γ ≃ δ) (b : β) :
    (Equiv.sumCongr e₁ e₂).symm (.inl b) = .inl (e₁.symm b) := rfl

private lemma sumCongr_symm_inr {α β γ δ : Type*} (e₁ : α ≃ β) (e₂ : γ ≃ δ) (d : δ) :
    (Equiv.sumCongr e₁ e₂).symm (.inr d) = .inr (e₂.symm d) := rfl

private lemma zwEdgeFinEquiv_symm_val (Cs : CNF ℕ) (x : ZWEdgeIdx Cs) :
    ((zwEdgeFinEquiv Cs).symm x).1 = match x with
      | .e1 e => e.1
      | .e2 idx => (zwE1 Cs).length + idx.1
      | .e3 k r => (zwE1 Cs).length + ((zwE2 Cs).length + (k.1 * 8 + r.1))
      | .e4 d s r => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          (d.1 * (((zwFlatLits Cs).length + 1) * 6) + (s.1 * 6 + r.1))))
      | .e5 d s => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          ((zwE4 Cs).length + (d.1 * (zwFlatLits Cs).length + s.1))))
      | .e6 k r => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          ((zwE4 Cs).length + ((zwE5 Cs).length + (k.1 * 4 + r.1)))))
      | .e7 f r => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          ((zwE4 Cs).length + ((zwE5 Cs).length + ((zwE6 Cs).length + (f.1 * 2 + r.1))))))
      | .e8 j r => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          ((zwE4 Cs).length + ((zwE5 Cs).length + ((zwE6 Cs).length +
          ((zwE7 Cs).length + (j.1 * 4 + r.1)))))))
      | .e9 j r => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          ((zwE4 Cs).length + ((zwE5 Cs).length + ((zwE6 Cs).length +
          ((zwE7 Cs).length + ((zwE8 Cs).length + (j.1 * 2 + r.1))))))))
      | .e10 r => (zwE1 Cs).length + ((zwE2 Cs).length + ((zwE3 Cs).length +
          ((zwE4 Cs).length + ((zwE5 Cs).length + ((zwE6 Cs).length +
          ((zwE7 Cs).length + ((zwE8 Cs).length + ((zwE9 Cs).length + r.1)))))))) := by
  rcases x with e | idx | ⟨k, r⟩ | ⟨d, s, r⟩ | ⟨d, s⟩ | ⟨k, r⟩ | ⟨f, r⟩ |
    ⟨j, r⟩ | ⟨j, r⟩ | r <;>
  ( simp only [zwEdgeFinEquiv, zwTail2, zwTail3, zwTail4, zwTail5, zwTail6, zwTail7,
      zwTail8, zwTail9, Equiv.symm_trans_apply, zwEdgeSumEquiv, Equiv.coe_fn_symm_mk]
    repeat (first | rw [Equiv.symm_trans_apply] | rw [sumCongr_symm_inl] |
      rw [sumCongr_symm_inr] | rw [appendEquiv_symm_inl_val] | rw [appendEquiv_symm_inr_val] |
      rw [finCongr_symm_val]) )
  all_goals rfl

lemma zwCoreEdges_getElem_symm (Cs : CNF ℕ) (x : ZWEdgeIdx Cs) :
    (zwCoreEdges Cs)[((zwEdgeFinEquiv Cs).symm x).1]'(
      ((zwEdgeFinEquiv Cs).symm x).2) = zwEdgeEval Cs x := by
  have heq := zwCoreEdges_eq_append Cs
  have hval := zwEdgeFinEquiv_symm_val Cs x
  rcases x with e | idx | ⟨k, r⟩ | ⟨d, s, r⟩ | ⟨d, s⟩ | ⟨k, r⟩ | ⟨f, r⟩ |
    ⟨j, r⟩ | ⟨j, r⟩ | r
  · refine (list_getElem_eq_of_eq heq (j := ⟨e.1,
      by simp only [List.length_append, zwE1_length]; omega⟩) hval).trans ?_
    rw [List.getElem_append_left (by dsimp; rw [zwE1_length]; exact e.2)]
    simp [zwE1, zwEdgeEval]
  · refine (list_getElem_eq_of_eq heq (j := ⟨(zwE1 Cs).length + idx.1,
      by simp only [List.length_append, zwE2_length]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs) _ (by rw [List.length_append, zwE2_length]; omega),
      List.getElem_append_left (by rw [zwE2_length]; exact idx.2)]
    simp [zwE2, zwEdgeEval]
  · have h3len : k.1 * 8 + r.1 < (zwE3 Cs).length := by
      dsimp only [zwE3]; rw [length_flatMap_range_const _ 8 _ fun _ _ ↦ rfl]; nlinarith [k.2, r.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), List.getElem_append_left h3len]
    · dsimp only [zwE3]
      refine (getElem_flatMap_range_const _ 8 (fun k ↦ zwE3Block Cs k)
        (fun _ _ ↦ rfl) _ _ k.2 r.2 h3len).trans ?_
      rcases r with ⟨r, hr⟩; interval_cases r <;> simp [zwE3Block, zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h4len : d.1 * (((zwFlatLits Cs).length + 1) * 6) + (s.1 * 6 + r.1) < (zwE4 Cs).length := by
      dsimp only [zwE4]
      rw [length_flatMap_range_const _ _ _ fun _ _ ↦ length_flatMap_range_const _ 6 _ fun _ _ ↦ rfl]
      have hsr : s.1 * 6 + r.1 < ((zwFlatLits Cs).length + 1) * 6 := by nlinarith [s.2, r.2]
      nlinarith [d.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs),
      getElem_append_add (zwE3 Cs), List.getElem_append_left h4len]
    · dsimp only [zwE4]
      refine (getElem_flatMap_range_const _ _ _
        (fun _ _ ↦ length_flatMap_range_const _ 6 _ fun _ _ ↦ rfl)
        d.1 (s.1 * 6 + r.1) d.2 (by nlinarith [s.2, r.2]) h4len).trans ?_
      refine (getElem_flatMap_range_const _ 6 (fun s' ↦ zwE4Step Cs d.1 s') (fun _ _ ↦ rfl)
        s.1 r.1 s.2 r.2 (by
          rw [length_flatMap_range_const _ 6 _ fun _ _ ↦ rfl]; nlinarith [s.2, r.2])).trans ?_
      rcases r with ⟨r, hr⟩; interval_cases r <;> simp [zwE4Step, zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h5len : d.1 * (zwFlatLits Cs).length + s.1 < (zwE5 Cs).length := by
      dsimp only [zwE5]
      rw [length_flatMap_range_const (zwNumZ2 (zwFlatLits Cs)) (zwFlatLits Cs).length _
        fun _ _ ↦ by simp]
      nlinarith [d.2, s.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), getElem_append_add (zwE3 Cs),
      getElem_append_add (zwE4 Cs), List.getElem_append_left h5len]
    · dsimp only [zwE5]
      refine (getElem_flatMap_range_const (zwNumZ2 (zwFlatLits Cs)) (zwFlatLits Cs).length _
        (fun _ _ ↦ by simp) d.1 s.1 d.2 s.2 h5len).trans ?_
      simp [zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h6len : k.1 * 4 + r.1 < (zwE6 Cs).length := by
      dsimp only [zwE6]; rw [length_flatMap_range_const _ 4 _ fun _ _ ↦ rfl]; nlinarith [k.2, r.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), getElem_append_add (zwE3 Cs),
      getElem_append_add (zwE4 Cs), getElem_append_add (zwE5 Cs), List.getElem_append_left h6len]
    · dsimp only [zwE6]
      refine (getElem_flatMap_range_const _ 4 (fun k ↦ zwE6Block Cs k)
        (fun _ _ ↦ rfl) k.1 r.1 k.2 r.2 h6len).trans ?_
      rcases r with ⟨r, hr⟩; interval_cases r <;> simp [zwE6Block, zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h7len : f.1 * 2 + r.1 < (zwE7 Cs).length := by
      dsimp only [zwE7]; rw [length_flatMap_range_const _ 2 _ fun _ _ ↦ rfl]; nlinarith [f.2, r.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), getElem_append_add (zwE3 Cs),
      getElem_append_add (zwE4 Cs), getElem_append_add (zwE5 Cs), getElem_append_add (zwE6 Cs),
      List.getElem_append_left h7len]
    · dsimp only [zwE7]
      refine (getElem_flatMap_range_const _ 2 (fun f ↦ zwE7Block Cs f)
        (fun _ _ ↦ rfl) f.1 r.1 f.2 r.2 h7len).trans ?_
      rcases r with ⟨r, hr⟩; interval_cases r <;> simp [zwE7Block, zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h8len : j.1 * 4 + r.1 < (zwE8 Cs).length := by
      dsimp only [zwE8]; rw [length_flatMap_range_const _ 4 _ fun _ _ ↦ rfl]; nlinarith [j.2, r.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), getElem_append_add (zwE3 Cs),
      getElem_append_add (zwE4 Cs), getElem_append_add (zwE5 Cs), getElem_append_add (zwE6 Cs),
      getElem_append_add (zwE7 Cs), List.getElem_append_left h8len]
    · dsimp only [zwE8]
      refine (getElem_flatMap_range_const _ 4 (fun j ↦ zwE8Block Cs j)
        (fun _ _ ↦ rfl) j.1 r.1 j.2 r.2 h8len).trans ?_
      rcases r with ⟨r, hr⟩; interval_cases r <;> simp [zwE8Block, zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h9len : j.1 * 2 + r.1 < (zwE9 Cs).length := by
      dsimp only [zwE9]; rw [length_flatMap_range_const _ 2 _ fun _ _ ↦ rfl]; nlinarith [j.2, r.2]
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), getElem_append_add (zwE3 Cs),
      getElem_append_add (zwE4 Cs), getElem_append_add (zwE5 Cs), getElem_append_add (zwE6 Cs),
      getElem_append_add (zwE7 Cs), getElem_append_add (zwE8 Cs), List.getElem_append_left h9len]
    · dsimp only [zwE9]
      refine (getElem_flatMap_range_const _ 2 (fun j ↦ zwE9Block Cs j)
        (fun _ _ ↦ rfl) j.1 r.1 j.2 r.2 h9len).trans ?_
      rcases r with ⟨r, hr⟩; interval_cases r <;> simp [zwE9Block, zwEdgeEval]
    all_goals simp only [List.length_append]; omega
  · have h10len : r.1 < (zwE10 Cs).length := by rw [zwE10_length]; exact r.2
    refine (list_getElem_eq_of_eq heq
      (j := ⟨_, by simp only [List.length_append]; omega⟩) hval).trans ?_
    rw [getElem_append_add (zwE1 Cs), getElem_append_add (zwE2 Cs), getElem_append_add (zwE3 Cs),
      getElem_append_add (zwE4 Cs), getElem_append_add (zwE5 Cs), getElem_append_add (zwE6 Cs),
      getElem_append_add (zwE7 Cs), getElem_append_add (zwE8 Cs), getElem_append_add (zwE9 Cs)]
    · have hr2 : r.1 = 0 ∨ r.1 = 1 := by have := r.2; split_ifs at this <;> omega
      rcases hr2 with hr0 | hr1
      · simp [zwE10, zwEdgeEval, hr0]; split_ifs <;> rfl
      · have hmod : zwVpre Cs % 2 == 0 := by
          have := r.2; split_ifs at this with hm <;> [exact hm; omega]
        simp [zwE10, zwEdgeEval, hr1, hmod]
    · exact h10len
    all_goals simp only [List.length_append]; omega

/-- Factorization equivalence splitting `(ZWEdgeIdx Cs → Bool)` into the `10` independent edge-wire
families. -/
def zwWireEquiv (Cs : CNF ℕ) :
    (ZWEdgeIdx Cs → Bool) ≃
      (Fin (zwFlatLits Cs).length → Bool) ×
      (Fin (zwNegOccs (zwFlatLits Cs)).length → Bool) ×
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool) ×
      (Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool) ×
      (Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool) ×
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool) ×
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool) ×
      (Fin ((zwFlatLits Cs).length - 1) → Fin 4 → Bool) ×
      (Fin ((zwFlatLits Cs).length - 1) → Fin 2 → Bool) ×
      (Fin (if zwVpre Cs % 2 == 0 then 2 else 1) → Bool) where
  toFun b :=
    (fun e ↦ b (.e1 e), fun idx ↦ b (.e2 idx), fun k r ↦ b (.e3 k r),
     fun d s r ↦ b (.e4 d s r), fun d s ↦ b (.e5 d s), fun k r ↦ b (.e6 k r),
     fun f r ↦ b (.e7 f r), fun j r ↦ b (.e8 j r), fun j r ↦ b (.e9 j r),
     fun r ↦ b (.e10 r))
  invFun t
    | .e1 e => t.1 e | .e2 idx => t.2.1 idx | .e3 k r => t.2.2.1 k r
    | .e4 d s r => t.2.2.2.1 d s r | .e5 d s => t.2.2.2.2.1 d s
    | .e6 k r => t.2.2.2.2.2.1 k r | .e7 f r => t.2.2.2.2.2.2.1 f r
    | .e8 j r => t.2.2.2.2.2.2.2.1 j r | .e9 j r => t.2.2.2.2.2.2.2.2.1 j r
    | .e10 r => t.2.2.2.2.2.2.2.2.2 r
  left_inv b := by ext x; cases x <;> rfl
  right_inv t := by
    rcases t with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
    rfl

/-! ### 2. Structural Validity (`zwCoreGraph_valid`) and Edge Uniqueness (`zwCoreGraph_nodup`) -/

lemma zwFlatLits_pos_of_ne_nil {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    0 < (zwFlatLits Cs).length := by
  have hCs_pos : 0 < Cs.length := List.length_pos_of_ne_nil hCs
  have h0_ne : Cs[0] ≠ [] := hne _ (List.getElem_mem hCs_pos)
  have h0_pos : 0 < Cs[0].length := List.length_pos_of_ne_nil h0_ne
  obtain ⟨he, _⟩ := zwFlatLits_getElem Cs hCs_pos h0_pos
  omega

lemma zwBase_mono (Cs : CNF ℕ) :
    zwBaseNeg Cs ≤ zwBaseZ3 Cs ∧
      zwBaseZ3 Cs ≤ zwBaseDiag Cs ∧
      zwBaseDiag Cs ≤ zwBaseMerge Cs ∧
      zwBaseMerge Cs ≤ zwVpre Cs := by
  simp only [zwBaseNeg_def, zwBaseZ3_def, zwBaseDiag_def, zwBaseMerge_def, zwVpre_def]
  omega

lemma zwDiagV_lt_zwBaseMerge (Cs : CNF ℕ) {d s r : ℕ}
    (hd : d < zwNumZ2 (zwFlatLits Cs)) (hs : s ≤ (zwFlatLits Cs).length) (hr : r < 6) :
    zwDiagV Cs d s r < zwBaseMerge Cs := by
  rw [zwDiagV_def, zwBaseMerge_def]
  set L := (zwFlatLits Cs).length
  have h1 : 6 * s + r < 6 * (L + 1) := by omega
  have h2 : 6 * (L + 1) * d + (6 * s + r) < 6 * (L + 1) * d + 6 * (L + 1) := by omega
  have h3 : 6 * (L + 1) * d + 6 * (L + 1) = 6 * (L + 1) * (d + 1) := by ring
  have h4 : 6 * (L + 1) * (d + 1) ≤ 6 * (L + 1) * zwNumZ2 (zwFlatLits Cs) :=
    Nat.mul_le_mul_left _ hd
  omega

lemma zwZ3V_lt_zwBaseDiag (Cs : CNF ℕ) {k r : ℕ}
    (hk : k < (zwNonFirstOccs (zwFlatLits Cs)).length) (hr : r < 8) :
    zwZ3V Cs k r < zwBaseDiag Cs := by
  rw [zwZ3V_def, zwBaseDiag_def]; omega

lemma zwMergeV_lt_zwVpre (Cs : CNF ℕ) {j r : ℕ}
    (hj : j < (zwFlatLits Cs).length - 1) (hr : r < 4) :
    zwMergeV Cs j r < zwVpre Cs := by
  rw [zwMergeV_def, zwVpre_def]; omega

lemma zwFinalZVert_lt_zwVpre {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length) :
    zwFinalZVert Cs < zwVpre Cs := by
  rw [zwFinalZVert_def]
  split_ifs with hL1
  · have hlen : 0 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; exact hL
    have hmem : (zwZ1Ports Cs).getD 0 0 ∈ zwZ1Ports Cs :=
      List.getD_eq_getElem _ _ hlen ▸ List.getElem_mem hlen
    exact (zwZ1Ports_bounds Cs hmem).2.trans_le (zwBase_mono Cs).2.2.2
  · have hlt : (zwFlatLits Cs).length - 2 < (zwFlatLits Cs).length - 1 := by omega
    exact zwMergeV_lt_zwVpre Cs hlt (by omega)

lemma zwEdgeEval_valid {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (x : ZWEdgeIdx Cs) :
    let p := zwEdgeEval Cs x
    p.1 < p.2 ∧ p.2 < zwVpre Cs + (if zwVpre Cs % 2 == 0 then 2 else 1) := by
  set lits := zwFlatLits Cs
  set L := lits.length
  have hL : 0 < L := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  have hvpre_lt : zwVpre Cs < zwVpre Cs + (if zwVpre Cs % 2 == 0 then 2 else 1) := by
    split_ifs <;> omega
  rcases x with e | idx | ⟨k, r⟩ | ⟨d, s, r⟩ | ⟨d, s⟩ | ⟨k, r⟩ | ⟨f, r⟩ |
    ⟨j, r⟩ | ⟨j, r⟩ | r
  · dsimp only [zwEdgeEval]
    have hc : zwClauseOf Cs e.1 < zwBaseNeg Cs := zwClauseOf_lt Cs e.2
    by_cases hpol : ((zwFlatLits Cs).getD e.1 (0, false)).2
    · simp only [hpol, ↓reduceIte]
      rcases zwVarPort_cases Cs e.2 with ⟨_, _, hb, ht⟩ | ⟨_, _, _, _, _, hb, ht⟩ |
          ⟨_, _, hb, ht⟩ <;>
        exact ⟨by omega, (by omega : zwVarPort Cs e.1 < zwVpre Cs).trans hvpre_lt⟩
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte]
      have he_neg : e.1 ∈ zwNegOccs lits :=
        mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr hpol⟩
      have hidx := zwFilterIdx_lt_raw he_neg
      rw [zwBaseZ3_def] at hm
      dsimp only [lits] at hidx
      exact ⟨by omega, (by omega :
        zwBaseNeg Cs + zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e.1 < zwVpre Cs).trans hvpre_lt⟩
  · dsimp only [zwEdgeEval]
    have he_mem : (zwNegOccs lits).getD idx.1 0 ∈ zwNegOccs lits :=
      List.getD_eq_getElem _ _ idx.2 ▸ List.getElem_mem idx.2
    have he_lt : (zwNegOccs lits).getD idx.1 0 < L := (mem_zwNegOccs.mp he_mem).1
    have hidx2 := idx.2
    rcases zwVarPort_cases Cs he_lt with ⟨_, _, hb, ht⟩ | ⟨_, _, _, _, _, hb, ht⟩ |
        ⟨_, _, hb, ht⟩ <;>
      · rw [zwBaseZ3_def] at *
        dsimp only [lits] at *
        exact ⟨by omega, (by omega :
          zwVarPort Cs ((zwNegOccs (zwFlatLits Cs)).getD idx.1 0) < zwVpre Cs).trans hvpre_lt⟩
  · have h1 := zwZ3V_lt_zwBaseDiag Cs k.2 (by omega : 7 < 8)
    rw [zwZ3V_def] at h1
    rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval, zwZ3V_def] <;> omega
  · have hlt := zwDiagV_lt_zwBaseMerge Cs d.2 (Nat.lt_succ_iff.mp s.2) (by omega : 5 < 6)
    rw [zwDiagV_def] at hlt
    rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval, zwDiagV_def] <;> omega
  · dsimp only [zwEdgeEval]
    have hlt := zwDiagV_lt_zwBaseMerge Cs d.2 s.2 (by omega : 5 < 6)
    simp only [zwDiagV_def] at hlt ⊢
    omega
  · have hn : (zwOneOccs lits).length + 2 * k.1 + 1 < zwNumZ2 lits := by
      rw [zwNumZ2_def]; dsimp only [lits]; have hk := k.2; omega
    have hz1 := zwZ3V_lt_zwBaseDiag Cs k.2 (by omega : 7 < 8)
    have hd0 := zwDiagV_lt_zwBaseMerge Cs
      (by omega : (zwOneOccs lits).length + 2 * k.1 < zwNumZ2 lits) le_rfl (by omega : 1 < 6)
    have hd1 := zwDiagV_lt_zwBaseMerge Cs hn le_rfl (by omega : 1 < 6)
    simp only [zwZ3V_def, zwDiagV_def] at hz1 hd0 hd1 ⊢
    dsimp only [lits] at hz1 hd0 hd1 ⊢
    rcases r with ⟨r, hr⟩; interval_cases r <;>
      simp only [zwEdgeEval, zwZ3V_def, zwDiagV_def] <;> omega
  · have he_mem : (zwTwoPlusOccs lits).getD f.1 0 ∈ zwTwoPlusOccs lits :=
      List.getD_eq_getElem _ _ f.2 ▸ List.getElem_mem f.2
    obtain ⟨he_lt, h2p⟩ := mem_zwTwoPlusOccs.mp he_mem
    have he_nf : (zwTwoPlusOccs lits).getD f.1 0 ∈ zwNonFirstOccs lits := by
      refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
      cases h : (zwPrevOccs lits _).isEmpty
      · rfl
      · rw [List.isEmpty_iff.mp h] at h2p; simp at h2p
    have hprev_nf := (zwPredOcc_spec he_nf).2.2.2.1 he_mem
    have hdF : (zwOneOccs lits).length + 2 * (zwNonFirstOccs lits).length + f.1 <
        zwNumZ2 lits := by
      rw [zwNumZ2_def]; dsimp only [lits]; have hf := f.2; omega
    have hz1 := zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw he_nf) (by omega : 7 < 8)
    have hz0 := zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw hprev_nf) (by omega : 7 < 8)
    have hd := zwDiagV_lt_zwBaseMerge Cs hdF le_rfl (by omega : 1 < 6)
    simp only [zwZ3V_def, zwDiagV_def] at hz1 hz0 hd ⊢
    dsimp only [lits] at hz1 hz0 hd ⊢
    rcases r with ⟨r, hr⟩; interval_cases r <;>
      simp only [zwEdgeEval, zwZ3V_def, zwDiagV_def] <;> omega
  · have hlt := zwMergeV_lt_zwVpre Cs j.2 (by omega : 3 < 4)
    rw [zwMergeV_def] at hlt
    rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval, zwMergeV_def] <;> omega
  · have hj := j.2
    rcases r with ⟨r, hr⟩; interval_cases r <;> simp only [zwEdgeEval]
    · by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        have hlen : 0 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; exact hL
        have hmem := List.getD_eq_getElem _ 0 hlen ▸ List.getElem_mem hlen
        have hb := zwZ1Ports_bounds Cs hmem
        have hlt := zwMergeV_lt_zwVpre Cs hj (by omega : 3 < 4)
        simp only [zwMergeV_def] at hlt ⊢; omega
      · simp only [hj0, ↓reduceIte]
        have h1 := zwMergeV_lt_zwVpre Cs (by omega : j.1 - 1 < (zwFlatLits Cs).length - 1)
          (by omega : 3 < 4)
        have h2 := zwMergeV_lt_zwVpre Cs hj (by omega : 3 < 4)
        simp only [zwMergeV_def] at h1 h2 ⊢; omega
    · have hlen : j.1 + 1 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; omega
      have hmem := List.getD_eq_getElem _ 0 hlen ▸ List.getElem_mem hlen
      have hb := zwZ1Ports_bounds Cs hmem
      have hlt := zwMergeV_lt_zwVpre Cs hj (by omega : 3 < 4)
      simp only [zwMergeV_def] at hlt ⊢; omega
  · have hr2 : r.1 = 0 ∨ r.1 = 1 := by have := r.2; split_ifs at this <;> omega
    rcases hr2 with hr0 | hr1
    · have hr : r = ⟨0, by split_ifs <;> omega⟩ := Fin.ext hr0
      rw [hr]
      dsimp only [zwEdgeEval]
      have hvz := zwFinalZVert_lt_zwVpre hL
      exact ⟨hvz, hvpre_lt⟩
    · have hmod : zwVpre Cs % 2 == 0 := by
        have := r.2; split_ifs at this with hm0 <;> [exact hm0; omega]
      have hr : r = ⟨1, by simp [hmod]⟩ := Fin.ext hr1
      rw [hr]
      dsimp only [zwEdgeEval]
      simp [hmod]

/-- Validity of `zwCoreGraph Cs` for every non-empty `CNF` with non-empty clauses. -/
theorem zwCoreGraph_valid {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    ∀ p ∈ zwCoreEdges Cs,
      p.1 < p.2 ∧ p.2 < zwVpre Cs + (if zwVpre Cs % 2 == 0 then 2 else 1) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  let x := zwEdgeFinEquiv Cs ⟨i, hi⟩
  have hsymm : (zwEdgeFinEquiv Cs).symm x = ⟨i, hi⟩ := (zwEdgeFinEquiv Cs).symm_apply_apply _
  have hget : (zwCoreEdges Cs)[i]'hi = zwEdgeEval Cs x := by
    rw [← zwCoreEdges_getElem_symm Cs x]; simp [hsymm]
  rw [hget]
  exact zwEdgeEval_valid hCs hne x

private def zwEdgeBucket (Cs : CNF ℕ) (p : ℕ × ℕ) : ℕ :=
  let L := (zwFlatLits Cs).length
  let nOne := (zwOneOccs (zwFlatLits Cs)).length
  let c := (zwNonFirstOccs (zwFlatLits Cs)).length
  if zwVpre Cs ≤ p.2 then 9
  else if zwBaseMerge Cs ≤ p.2 then
    if 2 ≤ (p.2 - zwBaseMerge Cs) % 4 then 7 else 8
  else if p.1 < zwBaseNeg Cs then 0
  else if p.1 < zwBaseZ3 Cs then 1
  else if p.1 < zwBaseDiag Cs then
    if p.2 < zwBaseDiag Cs then 2
    else if p.2 < zwBaseDiag Cs + 6 * (L + 1) * (nOne + 2 * c) then 3
    else 5
  else if (p.2 - zwBaseDiag Cs) % 6 ≠ 0 then 4 else 6

private lemma zwEdgeBucket_0 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1 : p.1 < zwBaseNeg Cs) (h2 : p.2 < zwBaseMerge Cs) :
    zwEdgeBucket Cs p = 0 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, h1]

private lemma zwEdgeBucket_1 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1a : zwBaseNeg Cs ≤ p.1) (h1b : p.1 < zwBaseZ3 Cs) (h2 : p.2 < zwBaseMerge Cs) :
    zwEdgeBucket Cs p = 1 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, show ¬(p.1 < zwBaseNeg Cs) by omega, h1b]

private lemma zwEdgeBucket_2 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1a : zwBaseZ3 Cs ≤ p.1) (h1b : p.1 < zwBaseDiag Cs) (h2 : p.2 < zwBaseDiag Cs) :
    zwEdgeBucket Cs p = 2 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, show ¬(p.1 < zwBaseNeg Cs) by omega,
    show ¬(p.1 < zwBaseZ3 Cs) by omega, h1b, h2]

private lemma zwEdgeBucket_3 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1a : zwBaseZ3 Cs ≤ p.1) (h1b : p.1 < zwBaseDiag Cs)
    (h2a : zwBaseDiag Cs ≤ p.2)
    (h2b : p.2 < zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) *
      ((zwOneOccs (zwFlatLits Cs)).length + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length))
    (h2m : p.2 < zwBaseMerge Cs) :
    zwEdgeBucket Cs p = 3 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, show ¬(p.1 < zwBaseNeg Cs) by omega,
    show ¬(p.1 < zwBaseZ3 Cs) by omega, h1b, show ¬(p.2 < zwBaseDiag Cs) by omega, h2b]

private lemma zwEdgeBucket_5 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1a : zwBaseZ3 Cs ≤ p.1) (h1b : p.1 < zwBaseDiag Cs)
    (h2a : zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) *
      ((zwOneOccs (zwFlatLits Cs)).length + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length) ≤ p.2)
    (h2m : p.2 < zwBaseMerge Cs) :
    zwEdgeBucket Cs p = 5 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, show ¬(p.1 < zwBaseNeg Cs) by omega,
    show ¬(p.1 < zwBaseZ3 Cs) by omega, h1b, show ¬(p.2 < zwBaseDiag Cs) by omega,
    show ¬(p.2 < zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) *
      ((zwOneOccs (zwFlatLits Cs)).length + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length)) by omega]

private lemma zwEdgeBucket_4 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1a : zwBaseDiag Cs ≤ p.1) (h2m : p.2 < zwBaseMerge Cs)
    (hmod : (p.2 - zwBaseDiag Cs) % 6 ≠ 0) :
    zwEdgeBucket Cs p = 4 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, show ¬(p.1 < zwBaseNeg Cs) by omega,
    show ¬(p.1 < zwBaseZ3 Cs) by omega, show ¬(p.1 < zwBaseDiag Cs) by omega,
    eq_true hmod]

private lemma zwEdgeBucket_6 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h1a : zwBaseDiag Cs ≤ p.1) (h2m : p.2 < zwBaseMerge Cs)
    (hmod : (p.2 - zwBaseDiag Cs) % 6 = 0) :
    zwEdgeBucket Cs p = 6 := by
  have hm := zwBase_mono Cs
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte,
    show ¬(zwBaseMerge Cs ≤ p.2) by omega, show ¬(p.1 < zwBaseNeg Cs) by omega,
    show ¬(p.1 < zwBaseZ3 Cs) by omega, show ¬(p.1 < zwBaseDiag Cs) by omega,
    show ¬((p.2 - zwBaseDiag Cs) % 6 ≠ 0) by omega]

private lemma zwEdgeBucket_7 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h2a : zwBaseMerge Cs ≤ p.2) (h2b : p.2 < zwVpre Cs) (hmod : 2 ≤ (p.2 - zwBaseMerge Cs) % 4) :
    zwEdgeBucket Cs p = 7 := by
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte, h2a, hmod]

private lemma zwEdgeBucket_8 {Cs : CNF ℕ} {p : ℕ × ℕ}
    (h2a : zwBaseMerge Cs ≤ p.2) (h2b : p.2 < zwVpre Cs) (hmod : (p.2 - zwBaseMerge Cs) % 4 < 2) :
    zwEdgeBucket Cs p = 8 := by
  dsimp only [zwEdgeBucket]
  simp only [show ¬(zwVpre Cs ≤ p.2) by omega, ↓reduceIte, h2a,
    show ¬(2 ≤ (p.2 - zwBaseMerge Cs) % 4) by omega]

private lemma zwEdgeBucket_9 {Cs : CNF ℕ} {p : ℕ × ℕ} (h2a : zwVpre Cs ≤ p.2) :
    zwEdgeBucket Cs p = 9 := by
  dsimp only [zwEdgeBucket]
  simp only [h2a, ↓reduceIte]

private lemma zwEdgeBucket_eval {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (x : ZWEdgeIdx Cs) :
    zwEdgeBucket Cs (zwEdgeEval Cs x) = match x with
      | .e1 _ => 0 | .e2 _ => 1 | .e3 _ _ => 2 | .e4 _ _ _ => 4 | .e5 _ _ => 6
      | .e6 _ _ => 3 | .e7 _ _ => 5 | .e8 _ _ => 7 | .e9 _ _ => 8 | .e10 _ => 9 := by
  set lits := zwFlatLits Cs
  set L := lits.length
  set nOne := (zwOneOccs lits).length
  set c := (zwNonFirstOccs lits).length
  have hL : 0 < L := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  rcases x with e | idx | ⟨k, r⟩ | ⟨d, s, r⟩ | ⟨d, s⟩ | ⟨k, r⟩ | ⟨f, r⟩ |
    ⟨j, r⟩ | ⟨j, r⟩ | r
  · refine zwEdgeBucket_0 (zwClauseOf_lt Cs e.2) ?_
    dsimp only [zwEdgeEval]
    by_cases hpol : ((zwFlatLits Cs).getD e.1 (0, false)).2
    · simp only [hpol, ↓reduceIte]
      rcases zwVarPort_cases Cs e.2 with ⟨_, _, _, ht⟩ | ⟨_, _, _, _, _, _, ht⟩ |
          ⟨_, _, _, ht⟩ <;> omega
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte]
      have he_neg : e.1 ∈ zwNegOccs lits :=
        mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr hpol⟩
      have hidx := zwFilterIdx_lt_raw he_neg
      rw [zwBaseZ3_def] at hm
      dsimp only [lits] at hidx
      omega
  · have he_mem : (zwNegOccs lits).getD idx.1 0 ∈ zwNegOccs lits :=
      List.getD_eq_getElem _ _ idx.2 ▸ List.getElem_mem idx.2
    have he_lt : (zwNegOccs lits).getD idx.1 0 < L := (mem_zwNegOccs.mp he_mem).1
    have hp2 : zwVarPort Cs ((zwNegOccs lits).getD idx.1 0) < zwBaseMerge Cs := by
      rcases zwVarPort_cases Cs he_lt with ⟨_, _, _, ht⟩ | ⟨_, _, _, _, _, _, ht⟩ |
          ⟨_, _, _, ht⟩ <;> omega
    refine zwEdgeBucket_1 (by dsimp [zwEdgeEval]; omega) ?_ hp2
    simp only [zwEdgeEval, zwBaseZ3_def]; have := idx.2; omega
  · have hlt := zwZ3V_lt_zwBaseDiag Cs k.2 (by omega : 7 < 8)
    rw [zwZ3V_def] at hlt
    rcases r with ⟨r, hr⟩
    interval_cases r <;> exact zwEdgeBucket_2 (by simp only [zwEdgeEval, zwZ3V_def]; omega)
      (by simp only [zwEdgeEval, zwZ3V_def]; omega) (by simp only [zwEdgeEval, zwZ3V_def]; omega)
  · have hlt := zwDiagV_lt_zwBaseMerge Cs d.2 (Nat.lt_succ_iff.mp s.2) (by omega : 5 < 6)
    rw [zwDiagV_def] at hlt
    rcases r with ⟨r, hr⟩
    interval_cases r <;>
      refine zwEdgeBucket_4 (by simp only [zwEdgeEval, zwDiagV_def]; omega)
        (by simp only [zwEdgeEval, zwDiagV_def]; omega) ?_ <;>
      · simp only [zwEdgeEval, zwDiagV_def]
        have hsub : ∀ k, zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) * d.1 +
            6 * s.1 + k =
            zwBaseDiag Cs + (6 * (((zwFlatLits Cs).length + 1) * d.1 + s.1) + k) :=
          fun k ↦ by ring
        first | (rw [hsub 2, Nat.add_sub_cancel_left]; omega) |
                (rw [hsub 3, Nat.add_sub_cancel_left]; omega) |
                (rw [hsub 4, Nat.add_sub_cancel_left]; omega) |
                (rw [hsub 5, Nat.add_sub_cancel_left]; omega)
  · have hlt := zwDiagV_lt_zwBaseMerge Cs d.2 s.2 (by omega : 5 < 6)
    rw [zwDiagV_def] at hlt
    refine zwEdgeBucket_6 (by simp only [zwEdgeEval, zwDiagV_def]; omega)
      (by simp only [zwEdgeEval, zwDiagV_def]; omega) ?_
    simp only [zwEdgeEval, zwDiagV_def]
    have hlin : zwBaseDiag Cs + 6 * ((zwFlatLits Cs).length + 1) * d.1 + 6 * (s.1 + 1) + 0 =
        zwBaseDiag Cs + 6 * (((zwFlatLits Cs).length + 1) * d.1 + (s.1 + 1)) := by ring
    rw [hlin, Nat.add_sub_cancel_left]; omega
  · have h1 := zwZ3V_lt_zwBaseDiag Cs k.2 (by omega : 7 < 8)
    rw [zwZ3V_def] at h1
    have hk_le : (zwOneOccs (zwFlatLits Cs)).length + 2 * k.1 + 2 ≤
        (zwOneOccs (zwFlatLits Cs)).length + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length := by
      have := k.2; omega
    have hmul : 6 * ((zwFlatLits Cs).length + 1) * ((zwOneOccs (zwFlatLits Cs)).length +
        2 * k.1 + 2) ≤
        6 * ((zwFlatLits Cs).length + 1) * ((zwOneOccs (zwFlatLits Cs)).length +
          2 * (zwNonFirstOccs (zwFlatLits Cs)).length) :=
      Nat.mul_le_mul_left _ hk_le
    rcases r with ⟨r, hr⟩
    interval_cases r <;>
      refine zwEdgeBucket_3 (by simp only [zwEdgeEval, zwZ3V_def]; omega)
        (by simp only [zwEdgeEval, zwZ3V_def]; omega)
        (by simp only [zwEdgeEval, zwDiagV_def]; omega) ?_
        (by
          simp only [zwEdgeEval]
          exact zwDiagV_lt_zwBaseMerge Cs
            (by rw [zwNumZ2_def]; have := k.2; omega) (by omega) (by omega)) <;>
      · simp only [zwEdgeEval, zwDiagV_def]; nlinarith
  · have he_mem : (zwTwoPlusOccs lits).getD f.1 0 ∈ zwTwoPlusOccs lits :=
      List.getD_eq_getElem _ _ f.2 ▸ List.getElem_mem f.2
    obtain ⟨he_lt, h2p⟩ := mem_zwTwoPlusOccs.mp he_mem
    have he_nf : (zwTwoPlusOccs lits).getD f.1 0 ∈ zwNonFirstOccs lits := by
      refine mem_zwNonFirstOccs.mpr ⟨he_lt, ?_⟩
      cases h : (zwPrevOccs lits _).isEmpty
      · rfl
      · rw [List.isEmpty_iff.mp h] at h2p; simp at h2p
    have hprev_nf := (zwPredOcc_spec he_nf).2.2.2.1 he_mem
    have hdF : nOne + 2 * c + f.1 < zwNumZ2 lits := by
      rw [zwNumZ2_def]; dsimp only [nOne, c, lits]; have hf := f.2; omega
    have hz1 := zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw he_nf) (by omega : 7 < 8)
    have hz0 := zwZ3V_lt_zwBaseDiag Cs (zwFilterIdx_lt_raw hprev_nf) (by omega : 7 < 8)
    have h2 := zwDiagV_lt_zwBaseMerge Cs hdF le_rfl (by omega : 1 < 6)
    simp only [zwZ3V_def, zwDiagV_def] at hz1 hz0 h2 ⊢
    dsimp only [nOne, c, lits] at hz1 hz0 h2 ⊢
    have hmul : 6 * ((zwFlatLits Cs).length + 1) *
        ((zwOneOccs (zwFlatLits Cs)).length + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length) ≤
        6 * ((zwFlatLits Cs).length + 1) *
          ((zwOneOccs (zwFlatLits Cs)).length + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length +
            f.1) :=
      Nat.mul_le_mul_left _ (by omega)
    rcases r with ⟨r, hr⟩
    interval_cases r <;>
      refine zwEdgeBucket_5 (by simp only [zwEdgeEval, zwZ3V_def]; omega)
        (by simp only [zwEdgeEval, zwZ3V_def]; omega) ?_
        (by simp only [zwEdgeEval, zwDiagV_def]; omega) <;>
      · simp only [zwEdgeEval, zwDiagV_def]; nlinarith
  · have hlt := zwMergeV_lt_zwVpre Cs j.2 (by omega : 3 < 4)
    rw [zwMergeV_def] at hlt
    rcases r with ⟨r, hr⟩
    interval_cases r <;>
      refine zwEdgeBucket_7 (by simp only [zwEdgeEval, zwMergeV_def]; omega)
        (by simp only [zwEdgeEval, zwMergeV_def]; omega) ?_ <;>
      · simp only [zwEdgeEval, zwMergeV_def]
        have hsub : ∀ k, zwBaseMerge Cs + 4 * j.1 + k - zwBaseMerge Cs = 4 * j.1 + k :=
          fun k ↦ by omega
        rw [hsub]; omega
  · have hlt := zwMergeV_lt_zwVpre Cs j.2 (by omega : 3 < 4)
    rw [zwMergeV_def] at hlt
    rcases r with ⟨r, hr⟩
    interval_cases r <;>
      refine zwEdgeBucket_8 (by simp only [zwEdgeEval, zwMergeV_def]; omega)
        (by simp only [zwEdgeEval, zwMergeV_def]; omega) ?_ <;>
      · simp only [zwEdgeEval, zwMergeV_def]
        have hsub : ∀ k, zwBaseMerge Cs + 4 * j.1 + k - zwBaseMerge Cs = 4 * j.1 + k :=
          fun k ↦ by omega
        rw [hsub]; omega
  · exact zwEdgeBucket_9 (by
      rcases r with ⟨r, hr⟩
      split_ifs at hr <;> interval_cases r <;> simp only [zwEdgeEval] <;> omega)

private lemma zwDiagV_inj {Cs : CNF ℕ} {d₁ s₁ r₁ d₂ s₂ r₂ : ℕ}
    (hs₁ : s₁ ≤ (zwFlatLits Cs).length) (hs₂ : s₂ ≤ (zwFlatLits Cs).length)
    (hr₁ : r₁ < 6) (hr₂ : r₂ < 6) (heq : zwDiagV Cs d₁ s₁ r₁ = zwDiagV Cs d₂ s₂ r₂) :
    d₁ = d₂ ∧ s₁ = s₂ ∧ r₁ = r₂ := by
  rw [zwDiagV_def, zwDiagV_def] at heq
  set B := 6 * ((zwFlatLits Cs).length + 1)
  have hB : 0 < B := by positivity
  have hsum : B * d₁ + (6 * s₁ + r₁) = B * d₂ + (6 * s₂ + r₂) := by
    simpa [B, add_assoc] using heq
  have h1 : 6 * s₁ + r₁ < B := by dsimp only [B]; omega
  have h2 : 6 * s₂ + r₂ < B := by dsimp only [B]; omega
  have hmod := congrArg (· % B) hsum
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  have hs_eq : s₁ = s₂ := by omega
  have hr_eq : r₁ = r₂ := by omega
  have hd_mul : B * d₁ = B * d₂ := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left hB hd_mul, hs_eq, hr_eq⟩

lemma zwEdgeEval_injective {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    Function.Injective (zwEdgeEval Cs) := by
  intro x₁ x₂ heq
  have hL : 0 < (zwFlatLits Cs).length := zwFlatLits_pos_of_ne_nil hCs hne
  have hm := zwBase_mono Cs
  have hbuck : zwEdgeBucket Cs (zwEdgeEval Cs x₁) = zwEdgeBucket Cs (zwEdgeEval Cs x₂) :=
    congrArg (zwEdgeBucket Cs) heq
  rw [zwEdgeBucket_eval hCs hne x₁, zwEdgeBucket_eval hCs hne x₂] at hbuck
  cases x₁ <;> cases x₂ <;> dsimp only at hbuck <;>
    first | exact absurd hbuck (by decide) | clear hbuck
  · rename_i e₁ e₂
    have h2 : (zwEdgeEval Cs (.e1 e₁)).2 = (zwEdgeEval Cs (.e1 e₂)).2 := congrArg Prod.snd heq
    dsimp only [zwEdgeEval] at h2
    by_cases hp1 : ((zwFlatLits Cs).getD e₁.1 (0, false)).2 <;>
      by_cases hp2 : ((zwFlatLits Cs).getD e₂.1 (0, false)).2
    · simp only [hp1, hp2, ↓reduceIte] at h2
      exact congrArg ZWEdgeIdx.e1 (Fin.ext (zwVarPort_injOn Cs e₁.2 e₂.2 h2))
    · simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at h2
      have hidx := zwFilterIdx_lt_raw (mem_zwNegOccs.mpr ⟨e₂.2, Bool.eq_false_iff.mpr hp2⟩)
      rcases zwVarPort_cases Cs e₁.2 with ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ |
          ⟨_, _, hb, _⟩ <;> · rw [zwBaseZ3_def] at *; omega
    · simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at h2
      have hidx := zwFilterIdx_lt_raw (mem_zwNegOccs.mpr ⟨e₁.2, Bool.eq_false_iff.mpr hp1⟩)
      rcases zwVarPort_cases Cs e₂.2 with ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ |
          ⟨_, _, hb, _⟩ <;> · rw [zwBaseZ3_def] at *; omega
    · simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at h2
      have he₁_neg : e₁.1 ∈ zwNegOccs (zwFlatLits Cs) :=
        mem_zwNegOccs.mpr ⟨e₁.2, Bool.eq_false_iff.mpr hp1⟩
      have he₂_neg : e₂.1 ∈ zwNegOccs (zwFlatLits Cs) :=
        mem_zwNegOccs.mpr ⟨e₂.2, Bool.eq_false_iff.mpr hp2⟩
      have hidx : zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e₁.1 =
          zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e₂.1 := by omega
      exact congrArg ZWEdgeIdx.e1
        (Fin.ext (zwFilterIdx_injOn (zw_pairwise_filter_range _ _) he₁_neg he₂_neg hidx))
  · rename_i i₁ i₂
    have h1 : zwBaseNeg Cs + i₁.1 = zwBaseNeg Cs + i₂.1 := congrArg Prod.fst heq
    exact congrArg ZWEdgeIdx.e2 (Fin.ext (by omega))
  · rename_i k₁ r₁ k₂ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      · simp only [zwEdgeEval, zwZ3V_def, Prod.mk.injEq] at heq
        first | omega | exact congrArg₂ ZWEdgeIdx.e3 (Fin.ext (by omega)) rfl
  · rename_i d₁ s₁ r₁ d₂ s₂ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      · simp only [zwEdgeEval, Prod.mk.injEq] at heq
        obtain ⟨hd, hs, hr⟩ := zwDiagV_inj (Nat.lt_succ_iff.mp s₁.2) (Nat.lt_succ_iff.mp s₂.2)
          (by omega) (by omega) heq.1
        first
        | omega
        | (have heq2 := heq.2
           obtain ⟨_, _, hr2⟩ := zwDiagV_inj (Nat.lt_succ_iff.mp s₁.2) (Nat.lt_succ_iff.mp s₂.2)
             (by omega) (by omega) heq2
           first
           | omega
           | (cases Fin.ext hd; cases Fin.ext hs; rfl))
  · rename_i d₁ s₁ d₂ s₂
    simp only [zwEdgeEval, Prod.mk.injEq] at heq
    obtain ⟨hd, hs, _⟩ := zwDiagV_inj (Nat.le_of_lt s₁.2) (Nat.le_of_lt s₂.2)
      (by omega) (by omega) heq.1
    exact congrArg₂ ZWEdgeIdx.e5 (Fin.ext hd) (Fin.ext hs)
  · rename_i k₁ r₁ k₂ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      · simp only [zwEdgeEval, zwZ3V_def, Prod.mk.injEq] at heq
        obtain ⟨hd, hs, _⟩ := zwDiagV_inj (by omega) (by omega) (by omega) (by omega) heq.2
        first | omega | exact congrArg₂ ZWEdgeIdx.e6 (Fin.ext (by omega)) rfl
  · rename_i f₁ r₁ f₂ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      · simp only [zwEdgeEval, Prod.mk.injEq] at heq
        obtain ⟨hd, hs, _⟩ := zwDiagV_inj (by omega) (by omega) (by omega) (by omega) heq.2
        first | omega | exact congrArg₂ ZWEdgeIdx.e7 (Fin.ext (by omega)) rfl
  · rename_i j₁ r₁ j₂ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      · simp only [zwEdgeEval, zwMergeV_def, Prod.mk.injEq] at heq
        first | omega | exact congrArg₂ ZWEdgeIdx.e8 (Fin.ext (by omega)) rfl
  · rename_i j₁ r₁ j₂ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    interval_cases r₁ <;> interval_cases r₂ <;>
      · simp only [zwEdgeEval, zwMergeV_def, Prod.mk.injEq] at heq
        first | omega | exact congrArg₂ ZWEdgeIdx.e9 (Fin.ext (by omega)) rfl
  · rename_i r₁ r₂
    rcases r₁ with ⟨r₁, hr₁⟩; rcases r₂ with ⟨r₂, hr₂⟩
    by_cases hmod : (zwVpre Cs % 2 == 0) = true <;>
      simp only [hmod, ↓reduceIte, Bool.false_eq_true] at hr₁ hr₂ <;>
      interval_cases r₁ <;> interval_cases r₂ <;> simp only [zwEdgeEval, Prod.mk.injEq] at heq <;>
      first | exact congrArg ZWEdgeIdx.e10 rfl | (have := zwFinalZVert_lt_zwVpre hL; omega)

/-- Edge uniqueness of `zwCoreGraph Cs` for every non-empty `CNF` with non-empty clauses. -/
theorem zwCoreGraph_nodup {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    (zwCoreEdges Cs).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
  let x₁ := zwEdgeFinEquiv Cs ⟨i₁, hi₁⟩
  let x₂ := zwEdgeFinEquiv Cs ⟨i₂, hi₂⟩
  have hs1 : (zwEdgeFinEquiv Cs).symm x₁ = ⟨i₁, hi₁⟩ := (zwEdgeFinEquiv Cs).symm_apply_apply _
  have hs2 : (zwEdgeFinEquiv Cs).symm x₂ = ⟨i₂, hi₂⟩ := (zwEdgeFinEquiv Cs).symm_apply_apply _
  have h1 : (zwCoreEdges Cs)[i₁]'hi₁ = zwEdgeEval Cs x₁ := by
    rw [← zwCoreEdges_getElem_symm Cs x₁]; simp [hs1]
  have h2 : (zwCoreEdges Cs)[i₂]'hi₂ = zwEdgeEval Cs x₂ := by
    rw [← zwCoreEdges_getElem_symm Cs x₂]; simp [hs2]
  dsimp only at heq
  rw [h1, h2] at heq
  have hx := zwEdgeEval_injective hCs hne heq
  exact (zwEdgeFinEquiv Cs).injective hx

/-! ### 3. Incidence Helpers and Clause-Vertex Incidence -/

lemma zw_sorted_filter_lt_iff {S : List ℕ} (hS : S.Pairwise (· < ·)) {e : ℕ}
    (he : e ∈ S) (idx : Fin S.length) :
    zwFilterIdx S e = idx.1 ↔ e = S[idx.1]'idx.2 := by
  have hget := (zw_sorted_filter_lt_getElem hS he).2
  constructor
  · intro h; rw [← hget]; congr 1
  · rintro rfl; exact (hS.nodup.getElem_inj_iff).mp (by rw [hget])

lemma incZWEdges_of_nodup_iff {Cs : CNF ℕ} {u : ℕ} {S : List (ZWEdgeIdx Cs)}
    (hnd : S.Nodup)
    (hiff : ∀ x : ZWEdgeIdx Cs,
      (zwEdgeEval Cs x).1 = u ∨ (zwEdgeEval Cs x).2 = u ↔ x ∈ S) :
    (incEdgeIdxs (zwCoreEdges Cs) u).Perm (S.map (zwEdgeFinEquiv Cs).symm) := by
  refine List.perm_of_nodup_nodup_toFinset_eq (nodup_incEdgeIdxs _ _)
    (hnd.map (zwEdgeFinEquiv Cs).symm.injective) ?_
  ext e
  simp only [List.mem_toFinset, mem_incEdgeIdxs_iff, List.mem_map]
  have he : (zwEdgeFinEquiv Cs).symm (zwEdgeFinEquiv Cs e) = e :=
    (zwEdgeFinEquiv Cs).symm_apply_apply e
  have hget : (zwCoreEdges Cs)[e] = zwEdgeEval Cs (zwEdgeFinEquiv Cs e) := by
    simpa [he] using zwCoreEdges_getElem_symm Cs (zwEdgeFinEquiv Cs e)
  rw [hget, hiff]
  constructor
  · intro h; exact ⟨zwEdgeFinEquiv Cs e, h, he⟩
  · rintro ⟨x, hx, rfl⟩; simpa using hx

/-- Clause-vertex incidence characterization. -/
theorem incZWEdges_clause {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (u : Fin Cs.length) :
    (incEdgeIdxs (zwCoreEdges Cs) u.1).Perm
      (((List.finRange Cs[u.1].length).map fun i ↦
        ZWEdgeIdx.e1 ⟨zwLitPrefixLen Cs u.1 + i.1,
          (zwFlatLits_getElem Cs u.2 i.2).1⟩).map (zwEdgeFinEquiv Cs).symm) := by
  refine incZWEdges_of_nodup_iff ?_ ?_
  · rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
    intro a _ b _ hab
    have h := congrArg (fun x ↦ match x with | .e1 e => e.1 | _ => 0) hab
    dsimp only at h; exact Fin.ext (by omega)
  · intro x
    have hL := zwFlatLits_pos_of_ne_nil hCs hne
    have hm := zwBase_mono Cs
    have hu_lt : u.1 < zwBaseNeg Cs := u.2
    rcases x with e | idx | ⟨k, r3⟩ | ⟨d, s, r4⟩ | ⟨d, s⟩ | ⟨k, r6⟩ | ⟨f, r7⟩ |
      ⟨j, r8⟩ | ⟨j, r9⟩ | r10
    · simp only [List.mem_map, List.mem_finRange, true_and, zwEdgeEval]
      have h2_ge : zwBaseNeg Cs ≤
          if ((zwFlatLits Cs).getD e.1 (0, false)).2 then zwVarPort Cs e.1
          else zwBaseNeg Cs + zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e.1 := by
        split_ifs
        · rcases zwVarPort_cases Cs e.2 with ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ |
              ⟨_, _, hb, _⟩ <;> omega
        · omega
      constructor
      · rintro (hc | hc)
        · obtain ⟨hlo, hhi⟩ := zwClauseOf_spec hne e.2
          rw [hc, zwLitPrefixLen_succ, List.getD_eq_getElem _ _ u.2] at hhi
          rw [hc] at hlo
          exact ⟨⟨e.1 - zwLitPrefixLen Cs u.1, by omega⟩,
            congrArg ZWEdgeIdx.e1 (Fin.ext (by dsimp; omega))⟩
        · omega
      · rintro ⟨i, hi⟩
        left
        have he_eq : e.1 = zwLitPrefixLen Cs u.1 + i.1 :=
          (congrArg (fun x ↦ match x with | .e1 e => e.1 | _ => 0) hi).symm
        obtain ⟨hlo, hhi⟩ := zwClauseOf_spec hne e.2
        have hlt_u1 : zwClauseOf Cs e.1 < u.1 + 1 := by
          by_contra hge
          have := zwLitPrefixLen_mono Cs (show u.1 + 1 ≤ zwClauseOf Cs e.1 by omega)
          rw [zwLitPrefixLen_succ, List.getD_eq_getElem _ _ u.2] at this
          have : i.1 < Cs[u.1].length := i.2; omega
        have hu_le : u.1 ≤ zwClauseOf Cs e.1 := by
          by_contra hlt
          have := zwLitPrefixLen_mono Cs (show zwClauseOf Cs e.1 + 1 ≤ u.1 by omega)
          omega
        omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      have he_lt := (mem_zwNegOccs.mp
        (List.getD_eq_getElem _ 0 idx.2 ▸ List.getElem_mem idx.2)).1
      rcases zwVarPort_cases Cs he_lt with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
          ⟨_, _, _, _⟩ <;> · dsimp only [zwEdgeEval] at h; omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      rcases r3 with ⟨r3, _⟩; interval_cases r3 <;> simp only [zwEdgeEval, zwZ3V_def] at h <;> omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      rcases r4 with ⟨r4, _⟩
      interval_cases r4 <;> simp only [zwEdgeEval, zwDiagV_def] at h <;> omega
    · exact ⟨fun h ↦ False.elim (by simp only [zwEdgeEval, zwDiagV_def] at h; omega), by simp⟩
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      rcases r6 with ⟨r6, _⟩; interval_cases r6 <;>
        simp only [zwEdgeEval, zwZ3V_def, zwDiagV_def] at h <;> omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      rcases r7 with ⟨r7, _⟩; interval_cases r7 <;>
        simp only [zwEdgeEval, zwZ3V_def, zwDiagV_def] at h <;> omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      rcases r8 with ⟨r8, _⟩; interval_cases r8 <;>
        simp only [zwEdgeEval, zwMergeV_def] at h <;> omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      have h0 : zwBaseZ3 Cs ≤ (zwZ1Ports Cs).getD 0 0 :=
        (zwZ1Ports_bounds Cs (List.getD_eq_getElem _ 0
          (by rw [zwZ1Ports_length]; exact hL) ▸ List.getElem_mem _)).1
      have h1 : zwBaseZ3 Cs ≤ (zwZ1Ports Cs).getD (j.1 + 1) 0 := by
        have hlen : j.1 + 1 < (zwZ1Ports Cs).length := by rw [zwZ1Ports_length]; have := j.2; omega
        rw [List.getD_eq_getElem _ 0 hlen]
        exact (zwZ1Ports_bounds Cs (List.getElem_mem hlen)).1
      rcases r9 with ⟨r9, _⟩; interval_cases r9 <;>
        simp only [zwEdgeEval, zwMergeV_def] at h <;> (try split_ifs at h) <;> omega
    · refine ⟨fun h ↦ False.elim ?_, by simp⟩
      have h0 : zwBaseZ3 Cs ≤ zwFinalZVert Cs := by
        rw [zwFinalZVert_def]; split_ifs
        · exact (zwZ1Ports_bounds Cs (List.getD_eq_getElem _ 0
            (by rw [zwZ1Ports_length]; exact hL) ▸ List.getElem_mem _)).1
        · rw [zwMergeV_def]; omega
      rcases r10 with ⟨r10, hr10⟩; split_ifs at hr10 <;> interval_cases r10 <;>
        simp only [zwEdgeEval] at h <;> omega

end Papers.arxiv_2304_02524

end
