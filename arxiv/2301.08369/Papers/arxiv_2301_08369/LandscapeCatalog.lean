module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.Defs
public import Papers.arxiv_2301_08369.IntegralityAndSoftness
public import Papers.arxiv_2301_08369.ShiftingTransforms
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Analysis.Real.Sqrt

/-!
# Appendix A & B Graph Classification, Discrepancies, and Irrational Soft Graphs

Formalizes Appendix A (`ck.tex:1684-1898`), Appendix B (`ck.tex:1901-2330`), and Section 6.10
(`ck.tex:1524-1566`) of Caputo and Knippel (`arXiv:2301.08369v1`).

## Main declarations

- `mkFinGraph`, `isConnected_of_checkConnected`, `edgeFinset_card_mkFinGraph`,
  `isLapEigenvector_of_checkInt`, `isLapEigenvector_perm_of_checkInt`: decidable `Fin n` graph
  builders with kernel-verified reachability, edge count, and `ℤ`-eigenvector soundness.
- `crsGraph5`, `crsGraph6`, `crsGraph5_connected_and_card`, `crsGraph6_connected_and_card`:
  Appendix A graphs `5.1..5.30` and `6.1..6.112`, `6.87B` with connectivity and edge counts.
- `appB5Rows`, `appB6Rows`, `appB5Rows_valid`, `appB6Rows_valid`: all `265` valid `1s..6s` rows
  verified via `decide` with explicit vertex permutations where Appendix B renumbers vertices.
- Discrepancies (`6.74`, `6.92`, `5.13`, `6.49`, `6.9`), `6.31` family, all-vertex softness
  (`6.69`, `6.8`, `6.13`), and irrational soft graphs (`5.16`, `5.21`, `5.24`, `5.30`).
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Part 1: Decidable `Fin n` Graphs and Sound `Bool` Checkers -/

section DecidableGraphCheckers

/-- Boolean adjacency predicate on `Fin n` from an explicit list of index pairs `es`. -/
@[expose] def mkFinGraphBool (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) : Bool :=
  a.1 != b.1 && es.any fun p ↦ (p.1 == a.1 && p.2 == b.1) || (p.1 == b.1 && p.2 == a.1)

/-- Simple graph on `Fin n` determined by an undirected edge list `es : List (ℕ × ℕ)`. -/
@[expose] def mkFinGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := mkFinGraphBool n es a b = true
  symm := ⟨fun a b h ↦ by
    simp only [mkFinGraphBool, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h.2 with ⟨p, hp, hd⟩; exact ⟨Ne.symm h.1, p, hp, hd.symm⟩⟩
  loopless := ⟨fun a h ↦ by simp [mkFinGraphBool] at h⟩

theorem mkFinGraph_def (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (mkFinGraph n es).Adj a b = (mkFinGraphBool n es a b = true) := rfl

@[simp]
theorem mkFinGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (mkFinGraph n es).Adj a b ↔
      a ≠ b ∧ ∃ p ∈ es, (p.1 = a.1 ∧ p.2 = b.1) ∨ (p.1 = b.1 ∧ p.2 = a.1) := by
  rw [mkFinGraph_def]; simp only [mkFinGraphBool, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Fin.ext_iff, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- Decidable adjacency instance for `mkFinGraph n es`. -/
instance instDecidableRelMkFinGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (mkFinGraph n es).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (mkFinGraphBool n es a b = true))

/-- Linear-time strict lexicographic sortedness check for edge lists `es : List (ℕ × ℕ)`. -/
@[expose] def esSorted : List (ℕ × ℕ) → Bool
  | [] | [_] => true
  | p :: q :: rest => (p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)) && esSorted (q :: rest)

/-- Normal-form edge check: every `(a, b)` satisfies `a < b < n` and `es` is strictly sorted. -/
@[expose] def esValid (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all (fun p ↦ p.1 < p.2 && p.2 < n) && esSorted es

private lemma esSorted_mem_lt {p q : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hs : esSorted (p :: rest) = true) (hq : q ∈ rest) :
    p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  induction rest generalizing p with
  | nil => simp at hq
  | cons r tl ih =>
    simp only [esSorted, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hs.1
    · have := ih hs.2 htl; omega

private lemma esSorted_nodup : ∀ {es : List (ℕ × ℕ)}, esSorted es = true → es.Nodup
  | [], _ => List.nodup_nil
  | p :: rest, hs => List.nodup_cons.mpr ⟨fun hm ↦ by have := esSorted_mem_lt hs hm; omega,
      esSorted_nodup (match rest with | [] => rfl | _ :: _ => ((Bool.and_eq_true _ _).mp hs).2)⟩

private lemma esValid_elim {n : ℕ} {es : List (ℕ × ℕ)} (h : esValid n es = true) :
    (∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) ∧ es.Nodup := by
  simp only [esValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, esSorted_nodup h.2⟩

/-- Decidable `k`-step reachability from vertex `0` along edge list `es`. -/
@[expose] def reachBool (es : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, u => u == 0
  | k + 1, u => reachBool es k u ||
      es.any fun p ↦ (p.1 == u && reachBool es k p.2) || (p.2 == u && reachBool es k p.1)

/-- Decidable connectivity check for `mkFinGraph n es` via `(n - 1)`-step reachability. -/
@[expose] def checkConnected (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (0 < n) && esValid n es && (List.range n).all (reachBool es (n - 1))

private lemma reachBool_sound {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hes : ∀ p ∈ es, p.1 < p.2 ∧ p.2 < n)
    (hadj : ∀ p ∈ es, ∀ ha hb, (mkFinGraph n es).Adj ⟨p.1, ha⟩ ⟨p.2, hb⟩) :
    ∀ k u, reachBool es k u = true →
      ∃ hu : u < n, (mkFinGraph n es).Reachable ⟨0, hn⟩ ⟨u, hu⟩
  | 0, u, h => by
    simp only [reachBool, beq_iff_eq] at h; subst h; exact ⟨hn, SimpleGraph.Reachable.refl _⟩
  | k + 1, u, h => by
    simp only [reachBool, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with hk | ⟨p, hp, ⟨rfl, hr⟩ | ⟨rfl, hr⟩⟩
    · exact reachBool_sound hn hes hadj k u hk
    · obtain ⟨h2, hr2⟩ := reachBool_sound hn hes hadj k p.2 hr
      have h1 : p.1 < n := Nat.lt_trans (hes p hp).1 (hes p hp).2
      exact ⟨h1, hr2.trans (hadj p hp h1 h2).symm.reachable⟩
    · obtain ⟨h1, hr1⟩ := reachBool_sound hn hes hadj k p.1 hr
      have h2 : p.2 < n := (hes p hp).2
      exact ⟨h2, hr1.trans (hadj p hp h1 h2).reachable⟩

/-- Soundness of `checkConnected`: `checkConnected n es = true` implies
`(mkFinGraph n es).Connected`. -/
theorem isConnected_of_checkConnected {n : ℕ} {es : List (ℕ × ℕ)}
    (h : checkConnected n es = true) : (mkFinGraph n es).Connected := by
  simp only [checkConnected, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hvalid⟩, hall⟩ := h
  obtain ⟨hes, _⟩ := esValid_elim hvalid
  have hadj : ∀ p ∈ es, ∀ ha hb, (mkFinGraph n es).Adj ⟨p.1, ha⟩ ⟨p.2, hb⟩ :=
    fun p hp ha hb ↦ (mkFinGraph_adj n es _ _).mpr ⟨fun heq ↦ by
      have hlt := (hes p hp).1; have : p.1 = p.2 := congrArg Fin.val heq; omega,
      p, hp, Or.inl ⟨rfl, rfl⟩⟩
  exact {
    preconnected := fun u v ↦
      ((reachBool_sound hn hes hadj (n - 1) u.1 (hall u.1 (List.mem_range.mpr u.2))).2.symm).trans
        (reachBool_sound hn hes hadj (n - 1) v.1 (hall v.1 (List.mem_range.mpr v.2))).2
    nonempty := ⟨⟨0, hn⟩⟩ }

private lemma mkFinGraph_cons_adj {n : ℕ} {p : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hes : ∀ q ∈ p :: rest, q.1 < q.2 ∧ q.2 < n) (hnodup : (p :: rest).Nodup) (i j : Fin n) :
    ((mkFinGraph n (p :: rest)).Adj i j ↔
      ((i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)) ∨ (mkFinGraph n rest).Adj i j) ∧
    ¬ (((i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)) ∧ (mkFinGraph n rest).Adj i j) := by
  have hp := hes p List.mem_cons_self; constructor
  · simp only [mkFinGraph_adj, List.mem_cons]; constructor
    · rintro ⟨hne, q, rfl | hq, hd⟩
      · exact Or.inl (hd.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
          fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)
      · exact Or.inr ⟨hne, q, hq, hd⟩
    · rintro (hc | ⟨hne, q, hq, hd⟩)
      · exact ⟨fun h ↦ by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;>
            have := congrArg Fin.val h <;> omega, p, Or.inl rfl,
          hc.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩) fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩⟩
      · exact ⟨hne, q, Or.inr hq, hd⟩
  · rintro ⟨hc, hr⟩; rw [mkFinGraph_adj] at hr
    rcases hr.2 with ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact (List.nodup_cons.mp hnodup).1 (Prod.ext (h1.trans hi) (h2.trans hj) ▸ hq)
    · have := (hes q (List.mem_cons_of_mem p hq)).1; omega
    · have := (hes q (List.mem_cons_of_mem p hq)).1; omega
    · exact (List.nodup_cons.mp hnodup).1 (Prod.ext (h1.trans hj) (h2.trans hi) ▸ hq)

private lemma edgeFinset_card_aux (n : ℕ) : ∀ (es : List (ℕ × ℕ)),
    (∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) → es.Nodup →
    (mkFinGraph n es).edgeFinset.card = es.length
  | [], _, _ => by
    have he : (mkFinGraph n []).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a b => simp [SimpleGraph.mem_edgeFinset]
    simp [he]
  | p :: rest, hes, hnodup => by
    have hp := hes p List.mem_cons_self; have ha : p.1 < n := Nat.lt_trans hp.1 hp.2
    let e0 : Sym2 (Fin n) := s(⟨p.1, ha⟩, ⟨p.2, hp.2⟩)
    have hnot : e0 ∉ (mkFinGraph n rest).edgeFinset := by
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, e0] using
        fun h ↦ (mkFinGraph_cons_adj hes hnodup ⟨p.1, ha⟩ ⟨p.2, hp.2⟩).2 ⟨Or.inl ⟨rfl, rfl⟩, h⟩
    have heq : (mkFinGraph n (p :: rest)).edgeFinset =
        insert e0 (mkFinGraph n rest).edgeFinset := by
      ext e; induction e using Sym2.ind with | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          e0, Sym2.eq_iff, Fin.ext_iff]
        rw [(mkFinGraph_cons_adj hes hnodup u v).1]
    rw [heq, Finset.card_insert_of_notMem hnot,
      edgeFinset_card_aux n rest (fun q hq ↦ hes q (List.mem_cons_of_mem p hq))
        (List.nodup_cons.mp hnodup).2, List.length_cons]

/-- Soundness of `esValid`: normal-form edge lists give
`(mkFinGraph n es).edgeFinset.card = es.length`. -/
theorem edgeFinset_card_mkFinGraph {n : ℕ} {es : List (ℕ × ℕ)}
    (h : esValid n es = true) : (mkFinGraph n es).edgeFinset.card = es.length :=
  have he := esValid_elim h; edgeFinset_card_aux n es he.1 he.2

/-- Single-edge Laplacian contribution to vertex `i`. -/
@[expose] def edgeStepInt (v : List ℤ) (i : ℕ) (p : ℕ × ℕ) : ℤ :=
  if p.1 == i then v.getD p.1 0 - v.getD p.2 0
  else if p.2 == i then v.getD p.2 0 - v.getD p.1 0 else 0

/-- Sum of Laplacian differences `(v_i - v_j)` over all edges incident to `i` in `es`. -/
@[expose] def edgeLapSumInt (es : List (ℕ × ℕ)) (v : List ℤ) (i : ℕ) : ℤ :=
  es.foldl (fun acc p ↦ acc + edgeStepInt v i p) 0

/-- Decidable check that `v : List ℤ` is a nonzero `lam`-eigenvector of `mkFinGraph n es`. -/
@[expose] def checkIntLapEig (n : ℕ) (es : List (ℕ × ℕ)) (lam : ℤ) (v : List ℤ) : Bool :=
  esValid n es && v.length == n && v.any (· != 0) &&
    (List.range n).all fun i ↦ edgeLapSumInt es v i == lam * v.getD i 0

/-- Real-valued vector on `Fin n` induced by `v : List ℤ`. -/
@[expose] def intVecReal (n : ℕ) (v : List ℤ) (i : Fin n) : ℝ := (v.getD i.1 0 : ℝ)

theorem intVecReal_def (n : ℕ) (v : List ℤ) :
    intVecReal n v = fun i : Fin n ↦ (v.getD i.1 0 : ℝ) := rfl

@[simp] theorem intVecReal_apply (n : ℕ) (v : List ℤ) (i : Fin n) :
    intVecReal n v i = (v.getD i.1 0 : ℝ) := rfl

private lemma list_getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma sum_neighborFinset_eq_ite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (f : V → ℝ) :
    (∑ j ∈ G.neighborFinset i, f j) = ∑ j : V, if G.Adj i j then f j else 0 := by
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma foldl_add_shift (l : List (ℕ × ℕ)) (g : ℕ × ℕ → ℤ) (a : ℤ) :
    l.foldl (fun acc p ↦ acc + g p) a = a + l.foldl (fun acc p ↦ acc + g p) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons p rest ih => simp only [List.foldl_cons, zero_add]; rw [ih (a + g p), ih (g p)]; ring

private lemma sum_edgeTerm {n : ℕ} (v : List ℤ) (i : Fin n) {p : ℕ × ℕ}
    (ha : p.1 < n) (hb : p.2 < n) (hlt : p.1 < p.2) :
    (∑ j : Fin n, if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then
      (v.getD i.1 0 : ℝ) - (v.getD j.1 0 : ℝ) else 0) = (edgeStepInt v i.1 p : ℝ) := by
  by_cases hi1 : i.1 = p.1
  · rw [Finset.sum_eq_single (⟨p.2, hb⟩ : Fin n)]
    · simp [edgeStepInt, hi1.symm]
    · intro j _ hj; have : j.1 ≠ p.2 := fun h ↦ hj (Fin.ext h)
      exact ite_eq_right_iff.mpr fun hc ↦ by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · by_cases hi2 : i.1 = p.2
    · rw [Finset.sum_eq_single (⟨p.1, ha⟩ : Fin n)]
      · simp [edgeStepInt, hi1, Ne.symm hi1, hi2.symm]
      · intro j _ hj; have : j.1 ≠ p.1 := fun h ↦ hj (Fin.ext h)
        exact ite_eq_right_iff.mpr fun hc ↦ by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hc ↦ by
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction]
      simp [edgeStepInt, Ne.symm hi1, Ne.symm hi2]

private lemma sum_mkFinGraph_aux {n : ℕ} (v : List ℤ) (i : Fin n) : ∀ (es : List (ℕ × ℕ)),
    (∀ p ∈ es, p.1 < p.2 ∧ p.2 < n) → es.Nodup →
    (∑ j : Fin n, if (mkFinGraph n es).Adj i j then
        (v.getD i.1 0 : ℝ) - (v.getD j.1 0 : ℝ) else 0) = (edgeLapSumInt es v i.1 : ℝ)
  | [], _, _ => by simp [edgeLapSumInt]
  | p :: rest, hes, hnodup => by
    have hp := hes p List.mem_cons_self; have ha : p.1 < n := Nat.lt_trans hp.1 hp.2
    have hsplit : ∀ j : Fin n, (if (mkFinGraph n (p :: rest)).Adj i j then
          (v.getD i.1 0 : ℝ) - (v.getD j.1 0 : ℝ) else 0) =
        (if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then
          (v.getD i.1 0 : ℝ) - (v.getD j.1 0 : ℝ) else 0) +
        (if (mkFinGraph n rest).Adj i j then
          (v.getD i.1 0 : ℝ) - (v.getD j.1 0 : ℝ) else 0) := by
      intro j; obtain ⟨hiff, hdisj⟩ := mkFinGraph_cons_adj hes hnodup i j
      by_cases hpj : (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)
      · have hr : ¬ (mkFinGraph n rest).Adj i j := fun h ↦ hdisj ⟨hpj, h⟩
        have hall := hiff.mpr (Or.inl hpj)
        simp only [hpj, hr, hall, ↓reduceIte, add_zero]
      · have hiff' : (mkFinGraph n (p :: rest)).Adj i j ↔ (mkFinGraph n rest).Adj i j :=
          ⟨fun h ↦ (hiff.mp h).resolve_left hpj, fun h ↦ hiff.mpr (Or.inr h)⟩
        simp only [hpj, hiff', ↓reduceIte, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_edgeTerm v i ha hp.2 hp.1, sum_mkFinGraph_aux v i rest
      (fun q hq ↦ hes q (List.mem_cons_of_mem p hq)) (List.nodup_cons.mp hnodup).2,
      show edgeLapSumInt (p :: rest) v i.1 = edgeStepInt v i.1 p + edgeLapSumInt rest v i.1 by
        simpa [edgeLapSumInt] using
          foldl_add_shift rest (edgeStepInt v i.1) (edgeStepInt v i.1 p),
      Int.cast_add]

/-- Soundness of `checkIntLapEig`: `checkIntLapEig n es lam v = true` implies
`IsLapEigenvector (mkFinGraph n es) (lam : ℝ) (intVecReal n v)`. -/
theorem isLapEigenvector_of_checkInt {n : ℕ} {es : List (ℕ × ℕ)} {lam : ℤ} {v : List ℤ}
    (h : checkIntLapEig n es lam v = true) :
    IsLapEigenvector (mkFinGraph n es) (lam : ℝ) (intVecReal n v) := by
  simp only [checkIntLapEig, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hvalid, _⟩, ⟨_, hkmem, hk0⟩⟩, heig⟩ := h
  rw [isLapEigenvector_iff]; refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hkmem
    have hv0 := congr_fun h0 ⟨idx, by omega⟩
    simp only [intVecReal_apply, Pi.zero_apply, Int.cast_eq_zero, list_getD_of_lt _ _ hidx] at hv0
    exact hk0 hv0
  · ext i; rw [SimpleGraph.lapMatrix_mulVec_apply', sum_neighborFinset_eq_ite]
    simp only [intVecReal_apply, Pi.smul_apply, smul_eq_mul]
    have hes := esValid_elim hvalid; rw [sum_mkFinGraph_aux v i es hes.1 hes.2]
    exact_mod_cast heig i.1 (List.mem_range.mpr i.2)

/-- Soft-graph extraction from `checkIntLapEig` and presence of a zero entry. -/
theorem isLambdaSoftGraph_of_checkInt {n : ℕ} {es : List (ℕ × ℕ)} {lam : ℤ} {v : List ℤ}
    (h : checkIntLapEig n es lam v = true) (hz : v.length == n && v.any (· == 0) = true) :
    IsLambdaSoftGraph (mkFinGraph n es) (lam : ℝ) := by
  have hz' := (Bool.and_eq_true _ _).mp hz; have hlen := beq_iff_eq.mp hz'.1
  obtain ⟨z, hzmem, hz0⟩ := List.any_eq_true.mp hz'.2
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hzmem
  rw [isLambdaSoftGraph_iff]
  refine ⟨intVecReal n v, isLapEigenvector_of_checkInt h, ⟨idx, by omega⟩, ?_⟩
  simp only [intVecReal_apply, list_getD_of_lt _ _ hidx]; exact_mod_cast beq_iff_eq.mp hz0

/-- Permutation validity check for vertex relabelings `p : List ℕ` of `Fin n`. -/
@[expose] def checkPerm (n : ℕ) (p : List ℕ) : Bool := p.length == n && p.all (· < n) && p.Nodup

/-- Validity check for an optional vertex permutation `opt : Option (List ℕ)`. -/
@[expose] def checkOptPerm (n : ℕ) (opt : Option (List ℕ)) : Bool :=
  match opt with | none => true | some p => checkPerm n p

/-- Apply an optional vertex permutation to `v : List ℤ`. -/
@[expose] def applyPermVec (v : List ℤ) (opt : Option (List ℕ)) : List ℤ :=
  match opt with | none => v | some p => p.map fun k ↦ v.getD k 0

private lemma checkPerm_elim {n : ℕ} {p : List ℕ} (hp : checkPerm n p = true) :
    (p.length = n ∧ ∀ k ∈ p, k < n) ∧ p.Nodup := by
  simpa [checkPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] using hp

/-- Construct `Equiv.Perm (Fin n)` from an optional permutation list `opt`. -/
noncomputable def permOfOptList (n : ℕ) (opt : Option (List ℕ)) : Equiv.Perm (Fin n) :=
  match opt with
  | none => Equiv.refl (Fin n)
  | some p =>
    if h : checkPerm n p = true then
      have hp := checkPerm_elim h
      let f : Fin n → Fin n := fun i ↦
        ⟨p[i.1]'(by omega), hp.1.2 _ (List.getElem_mem (by omega))⟩
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun i j hij ↦ Fin.ext ((hp.2.getElem_inj_iff).mp (congrArg Fin.val hij)), rfl⟩)
    else Equiv.refl (Fin n)

theorem permOfOptList_none (n : ℕ) : permOfOptList n none = Equiv.refl (Fin n) := by
  simp [permOfOptList]

theorem permOfOptList_some_apply {n : ℕ} {p : List ℕ} (hp : checkPerm n p = true) (i : Fin n) :
    (permOfOptList n (some p) i).1 = p.getD i.1 0 := by
  have hp' := checkPerm_elim hp; have hi : i.1 < p.length := by omega
  dsimp [permOfOptList]; split_ifs; exact (list_getD_of_lt _ _ hi).symm

theorem intVecReal_applyPermVec {n : ℕ} (v : List ℤ) {opt : Option (List ℕ)}
    (hopt : checkOptPerm n opt = true) :
    intVecReal n (applyPermVec v opt) = intVecReal n v ∘ permOfOptList n opt := by
  ext i; cases opt with
  | none => simp [applyPermVec, permOfOptList_none]
  | some p =>
    have hp := checkPerm_elim hopt; have hi : i.1 < p.length := by omega
    simp only [Function.comp_apply, intVecReal_apply, applyPermVec,
      permOfOptList_some_apply hopt i]
    rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, list_getD_of_lt _ _ hi]

/-- Soundness of integer Laplacian eigenvector checks under explicit vertex permutations. -/
theorem isLapEigenvector_perm_of_checkInt {n : ℕ} {es : List (ℕ × ℕ)} {lam : ℤ} {v : List ℤ}
    {opt : Option (List ℕ)} (hopt : checkOptPerm n opt = true)
    (heig : checkIntLapEig n es lam (applyPermVec v opt) = true) :
    IsLapEigenvector (mkFinGraph n es) (lam : ℝ) (intVecReal n v ∘ permOfOptList n opt) := by
  rw [← intVecReal_applyPermVec v hopt]; exact isLapEigenvector_of_checkInt heig

end DecidableGraphCheckers

/-! ### Part 2: Appendix A Catalog (`5.1..5.30` and `6.1..6.112`, `6.87B`) -/

section AppendixACatalog

/-- Appendix A table (`Table c51a30`, `ck.tex:1696-1725`):
`(nodes, links, edges)` for `5.1..5.30`. -/
@[expose] def crs5TableList : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2, 1, [(0, 1)]), (3, 3, [(0, 1), (0, 2), (1, 2)]), (3, 2, [(0, 1), (1, 2)]),
  (4, 6, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
  (4, 5, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]), (4, 4, [(0, 1), (0, 2), (1, 2), (2, 3)]),
  (4, 4, [(0, 1), (0, 3), (1, 2), (2, 3)]), (4, 3, [(0, 1), (1, 2), (1, 3)]),
  (4, 3, [(0, 1), (1, 2), (2, 3)]),
  (5, 10, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]),
  (5, 9, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]),
  (5, 8, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4)]),
  (5, 8, [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]),
  (5, 7, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4)]),
  (5, 7, [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)]),
  (5, 7, [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (2, 4), (3, 4)]),
  (5, 7, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)]),
  (5, 6, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (2, 4)]),
  (5, 6, [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4)]),
  (5, 6, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4)]),
  (5, 6, [(0, 1), (0, 4), (1, 2), (2, 3), (2, 4), (3, 4)]),
  (5, 6, [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)]),
  (5, 5, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4)]),
  (5, 5, [(0, 1), (1, 2), (1, 4), (2, 3), (2, 4)]),
  (5, 5, [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)]),
  (5, 5, [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4)]),
  (5, 5, [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]), (5, 4, [(0, 2), (1, 2), (2, 3), (2, 4)]),
  (5, 4, [(0, 1), (0, 2), (0, 3), (3, 4)]), (5, 4, [(0, 1), (1, 2), (2, 3), (3, 4)])]

/-- Appendix A `Table c1a30` (`6.1..6.30`, `ck.tex:1740-1769`). -/
@[expose] def crs6Table1 : List (ℕ × List (ℕ × ℕ)) := [
  (15, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
      (2, 5), (3, 4), (3, 5), (4, 5)]),
  (14, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
      (3, 4), (3, 5), (4, 5)]),
  (13, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4),
      (3, 5), (4, 5)]),
  (13, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4),
      (3, 5), (4, 5)]),
  (12, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4),
      (4, 5)]),
  (12, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4),
      (4, 5)]),
  (12, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4),
      (4, 5)]),
  (12, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5),
      (4, 5)]),
  (12, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5),
      (4, 5)]),
  (11, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (11, [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]),
  (11, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (11, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (11, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (11, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]),
  (11, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]),
  (11, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]),
  (11, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]),
  (10, [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 3), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]),
  (10, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]),
  (10, [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)])]
/-- Appendix A `Table c31a60` (`6.31..6.60`, `ck.tex:1783-1812`). -/
@[expose] def crs6Table2 : List (ℕ × List (ℕ × ℕ)) := [
  (10, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (10, [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (2, 3), (3, 4), (3, 5)]),
  (9, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)]),
  (9, [(0, 1), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]),
  (9, [(0, 1), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]),
  (9, [(0, 1), (0, 5), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 2), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 4), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (9, [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5)]),
  (8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5)]),
  (8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]),
  (8, [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)])]
/-- Appendix A `Table c61a90` (`6.61..6.90`, `ck.tex:1828-1858`). -/
@[expose] def crs6Table3 : List (ℕ × List (ℕ × ℕ)) := [
  (8, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (3, 4), (3, 5)]),
  (8, [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (4, 5)]),
  (8, [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 5), (1, 3), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)]),
  (8, [(0, 1), (0, 2), (0, 5), (1, 2), (2, 3), (2, 4), (3, 5), (4, 5)]),
  (8, [(0, 1), (0, 4), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (3, 4), (4, 5)]),
  (8, [(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (7, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (2, 4), (2, 5)]),
  (7, [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (3, 5)]),
  (7, [(0, 1), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 5)]),
  (7, [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5)]),
  (7, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4)]),
  (7, [(0, 1), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5)]),
  (7, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (2, 4), (4, 5)]),
  (7, [(0, 1), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (4, 5)]),
  (7, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5)]),
  (7, [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)]),
  (7, [(0, 1), (0, 4), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5)]),
  (7, [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (3, 4), (3, 5)]),
  (7, [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (3, 4), (3, 5)]),
  (7, [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4), (2, 5), (4, 5)]),
  (7, [(0, 1), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]),
  (7, [(0, 2), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)])]
/-- Appendix A `Table c91a112` + `6.87B` (`ck.tex:1872-1893, 1855`). -/
@[expose] def crs6Table4 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5)]),
  (7, [(0, 1), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (7, [(0, 1), (0, 4), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)]),
  (6, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5)]),
  (6, [(0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (6, [(0, 1), (1, 2), (1, 4), (2, 3), (2, 4), (4, 5)]),
  (6, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (4, 5)]),
  (6, [(0, 1), (1, 2), (2, 3), (2, 4), (3, 4), (4, 5)]),
  (6, [(0, 1), (1, 2), (1, 3), (3, 4), (3, 5), (4, 5)]),
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)]),
  (6, [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4), (2, 5)]),
  (6, [(0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (2, 5)]),
  (6, [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5)]),
  (6, [(0, 1), (0, 3), (1, 2), (2, 3), (2, 4), (4, 5)]),
  (6, [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4), (3, 5)]),
  (6, [(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]),
  (5, [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]), (5, [(0, 3), (1, 3), (2, 3), (3, 4), (4, 5)]),
  (5, [(0, 2), (1, 2), (2, 3), (3, 4), (3, 5)]), (5, [(0, 1), (1, 2), (2, 3), (2, 5), (3, 4)]),
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5)]), (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]),
  (7, [(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (3, 4), (4, 5)])]
/-- Combined Appendix A table for all `113` 6-node entries (`6.1..6.112` and `6.87B`). -/
@[expose] def crs6TableList : List (ℕ × List (ℕ × ℕ)) :=
  crs6Table1 ++ crs6Table2 ++ crs6Table3 ++ crs6Table4

/-- Number of vertices in Appendix A graph `5.(k+1)` (`k : Fin 30`). -/
abbrev crs5Nodes (k : Fin 30) : ℕ :=
  if k.1 = 0 then 2 else if k.1 ≤ 2 then 3 else if k.1 ≤ 8 then 4 else 5

/-- Number of edges listed in Appendix A for graph `5.(k+1)` (`k : Fin 30`). -/
@[expose] def crs5Links (k : Fin 30) : ℕ := (crs5TableList.getD k.1 (0, 0, [])).2.1

/-- Edge list of Appendix A graph `5.(k+1)` (`k : Fin 30`). -/
@[expose] def crs5Edges (k : Fin 30) : List (ℕ × ℕ) := (crs5TableList.getD k.1 (0, 0, [])).2.2

/-- Canonical `SimpleGraph (Fin (crs5Nodes k))` for Appendix A graph `5.(k+1)` (`k : Fin 30`). -/
abbrev crsGraph5 (k : Fin 30) : SimpleGraph (Fin (crs5Nodes k)) :=
  mkFinGraph (crs5Nodes k) (crs5Edges k)

/-- Number of edges listed in Appendix A for 6-node graph `idx : Fin 113`
(`0..111` for `6.1..6.112` and `112` for `6.87B`). -/
@[expose] def crs6Links (idx : Fin 113) : ℕ := (crs6TableList.getD idx.1 (0, [])).1

/-- Edge list of Appendix A 6-node graph `idx : Fin 113`. -/
@[expose] def crs6Edges (idx : Fin 113) : List (ℕ × ℕ) := (crs6TableList.getD idx.1 (0, [])).2

/-- Canonical `SimpleGraph (Fin 6)` for Appendix A 6-node graph `idx : Fin 113`
(`0..111` for `6.1..6.112` and `112` for `6.87B`). -/
abbrev crsGraph6 (idx : Fin 113) : SimpleGraph (Fin 6) := mkFinGraph 6 (crs6Edges idx)

/-- Appendix A graph `5.1` (`K_2`, 2 nodes, 1 link). -/
abbrev graph5_1 : SimpleGraph (Fin 2) := crsGraph5 0
/-- Appendix A graph `5.2` (`K_3`, 3 nodes, 3 links). -/
abbrev graph5_2 : SimpleGraph (Fin 3) := crsGraph5 1
/-- Appendix A graph `5.3` (`P_3`, 3 nodes, 2 links). -/
abbrev graph5_3 : SimpleGraph (Fin 3) := crsGraph5 2
/-- Appendix A graph `5.5` (`K_4 - e`, 4 nodes, 5 links). -/
abbrev graph5_5 : SimpleGraph (Fin 4) := crsGraph5 4
/-- Appendix A graph `5.7` (`C_4`, 4 nodes, 4 links). -/
abbrev graph5_7 : SimpleGraph (Fin 4) := crsGraph5 6
/-- Appendix A graph `5.10` (`K_5`, 5 nodes, 10 links). -/
abbrev graph5_10 : SimpleGraph (Fin 5) := crsGraph5 9
/-- Appendix A graph `5.11` (5 nodes, 9 links). -/
abbrev graph5_11 : SimpleGraph (Fin 5) := crsGraph5 10
/-- Appendix A graph `5.13` (5 nodes, 8 links). -/
abbrev graph5_13 : SimpleGraph (Fin 5) := crsGraph5 12
/-- Appendix A graph `5.15` (5 nodes, 7 links). -/
abbrev graph5_15 : SimpleGraph (Fin 5) := crsGraph5 14
/-- Appendix A graph `5.16` (5 nodes, 7 links). -/
abbrev graph5_16 : SimpleGraph (Fin 5) := crsGraph5 15
/-- Appendix A graph `5.20` (5 nodes, 6 links). -/
abbrev graph5_20 : SimpleGraph (Fin 5) := crsGraph5 19
/-- Appendix A graph `5.21` (5 nodes, 6 links). -/
abbrev graph5_21 : SimpleGraph (Fin 5) := crsGraph5 20
/-- Appendix A graph `5.22` (5 nodes, 6 links). -/
abbrev graph5_22 : SimpleGraph (Fin 5) := crsGraph5 21
/-- Appendix A graph `5.24` (5 nodes, 5 links). -/
abbrev graph5_24 : SimpleGraph (Fin 5) := crsGraph5 23
/-- Appendix A graph `5.28` (`S_5`, 5 nodes, 4 links). -/
abbrev graph5_28 : SimpleGraph (Fin 5) := crsGraph5 27
/-- Appendix A graph `5.30` (`P_5`, 5 nodes, 4 links). -/
abbrev graph5_30 : SimpleGraph (Fin 5) := crsGraph5 29

/-- Appendix A graph `6.2` (`K_6 - e`, 6 nodes, 14 links). -/
abbrev graph6_2 : SimpleGraph (Fin 6) := crsGraph6 1
/-- Appendix A graph `6.8` (6 nodes, 12 links). -/
abbrev graph6_8 : SimpleGraph (Fin 6) := crsGraph6 7
/-- Appendix A graph `6.9` (octahedron `K_{2,2,2}`, 6 nodes, 12 links). -/
abbrev graph6_9 : SimpleGraph (Fin 6) := crsGraph6 8
/-- Appendix A graph `6.13` (6 nodes, 11 links). -/
abbrev graph6_13 : SimpleGraph (Fin 6) := crsGraph6 12
/-- Appendix A graph `6.16` (6 nodes, 11 links). -/
abbrev graph6_16 : SimpleGraph (Fin 6) := crsGraph6 15
/-- Appendix A graph `6.31` (6 nodes, 10 links). -/
abbrev graph6_31 : SimpleGraph (Fin 6) := crsGraph6 30
/-- Appendix A graph `6.37` (`K_1 ∨ S_5`, 6 nodes, 9 links). -/
abbrev graph6_37 : SimpleGraph (Fin 6) := crsGraph6 36
/-- Appendix A graph `6.49` (6 nodes, 9 links). -/
abbrev graph6_49 : SimpleGraph (Fin 6) := crsGraph6 48
/-- Appendix A graph `6.61` (6 nodes, 8 links). -/
abbrev graph6_61 : SimpleGraph (Fin 6) := crsGraph6 60
/-- Appendix A graph `6.69` (6 nodes, 8 links). -/
abbrev graph6_69 : SimpleGraph (Fin 6) := crsGraph6 68
/-- Appendix A graph `6.70` (6 nodes, 8 links). -/
abbrev graph6_70 : SimpleGraph (Fin 6) := crsGraph6 69
/-- Appendix A graph `6.73` (6 nodes, 8 links). -/
abbrev graph6_73 : SimpleGraph (Fin 6) := crsGraph6 72
/-- Appendix A graph `6.74` (6 nodes, 8 links). -/
abbrev graph6_74 : SimpleGraph (Fin 6) := crsGraph6 73
/-- Appendix A graph `6.86` (6 nodes, 7 links). -/
abbrev graph6_86 : SimpleGraph (Fin 6) := crsGraph6 85
/-- Appendix A graph `6.87` (6 nodes, 7 links; duplicate of `6.86` in `ck.tex:1853-1854`). -/
abbrev graph6_87 : SimpleGraph (Fin 6) := crsGraph6 86
/-- Appendix A graph `6.87B` (6 nodes, 7 links, `ck.tex:1855`). -/
abbrev graph6_87B : SimpleGraph (Fin 6) := crsGraph6 112
/-- Appendix A graph `6.91` (6 nodes, 7 links). -/
abbrev graph6_91 : SimpleGraph (Fin 6) := crsGraph6 90
/-- Appendix A graph `6.92` (6 nodes, 7 links). -/
abbrev graph6_92 : SimpleGraph (Fin 6) := crsGraph6 91
/-- Appendix A graph `6.93` (6 nodes, 7 links). -/
abbrev graph6_93 : SimpleGraph (Fin 6) := crsGraph6 92
/-- Appendix A graph `6.103` (6 nodes, 6 links). -/
abbrev graph6_103 : SimpleGraph (Fin 6) := crsGraph6 102
/-- Appendix A graph `6.104` (6 nodes, 6 links; misprinted `103` at `ck.tex:1885`). -/
abbrev graph6_104 : SimpleGraph (Fin 6) := crsGraph6 103
/-- Appendix A graph `6.106` (`C_6`, 6 nodes, 6 links). -/
abbrev graph6_106 : SimpleGraph (Fin 6) := crsGraph6 105

private lemma all_split {α : Type*} (p : α → Bool) (n : ℕ) (l : List α)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

private lemma crs5_table_nodes (k : Fin 30) :
    (crs5TableList.getD k.1 (0, 0, [])).1 = crs5Nodes k := by fin_cases k <;> rfl

private abbrev crs5Ok (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  checkConnected e.1 e.2.2 && (e.2.2.length == e.2.1)
private abbrev crs6Ok (e : ℕ × List (ℕ × ℕ)) : Bool :=
  checkConnected 6 e.2 && (e.2.length == e.1)

private lemma crs5_entries_check : crs5TableList.all crs5Ok = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (by decide))
private lemma crs6_check1 : crs6Table1.all crs6Ok = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (by decide))
private lemma crs6_check2 : crs6Table2.all crs6Ok = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (by decide))
private lemma crs6_check3 : crs6Table3.all crs6Ok = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (by decide))
private lemma crs6_check4 : crs6Table4.all crs6Ok = true :=
  all_split _ 10 _ (by decide) (all_split _ 10 _ (by decide) (by decide))

private lemma crs6_entries_check : crs6TableList.all crs6Ok = true := by
  simp only [crs6TableList, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨crs6_check1, crs6_check2⟩, crs6_check3⟩, crs6_check4⟩

/-- Every graph `5.1..5.30` in Appendix A (`Table c51a30`) is connected and has exact edge count
`crs5Links k`. -/
theorem crsGraph5_connected_and_card (k : Fin 30) :
    (crsGraph5 k).Connected ∧ (crsGraph5 k).edgeFinset.card = crs5Links k := by
  have hlen : k.1 < crs5TableList.length := Nat.lt_of_lt_of_eq k.2 (by decide)
  have hent := List.all_eq_true.mp crs5_entries_check _ (List.getElem_mem hlen)
  simp only [crs5Ok, Bool.and_eq_true, beq_iff_eq] at hent
  have hget : crs5TableList[k.1] = crs5TableList.getD k.1 (0, 0, []) :=
    (list_getD_of_lt _ _ hlen).symm
  have hn : crs5TableList[k.1].1 = crs5Nodes k := hget ▸ crs5_table_nodes k
  rw [hn, show crs5TableList[k.1].2.2 = crs5Edges k by simp [crs5Edges, hget]] at hent
  exact ⟨isConnected_of_checkConnected hent.1, (edgeFinset_card_mkFinGraph
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hent.1).1).2).trans
    (hent.2.trans (by simp [crs5Links, hget]))⟩

/-- Every 6-node entry `6.1..6.112` and `6.87B` in Appendix A is connected and has exact edge
count `crs6Links idx`. -/
theorem crsGraph6_connected_and_card (idx : Fin 113) :
    (crsGraph6 idx).Connected ∧ (crsGraph6 idx).edgeFinset.card = crs6Links idx := by
  have hlen : idx.1 < crs6TableList.length := Nat.lt_of_lt_of_eq idx.2 (by decide)
  have hent := List.all_eq_true.mp crs6_entries_check _ (List.getElem_mem hlen)
  simp only [crs6Ok, Bool.and_eq_true, beq_iff_eq] at hent
  have hget : crs6TableList[idx.1] = crs6TableList.getD idx.1 (0, []) :=
    (list_getD_of_lt _ _ hlen).symm
  rw [show crs6TableList[idx.1].2 = crs6Edges idx by simp [crs6Edges, hget]] at hent
  exact ⟨isConnected_of_checkConnected hent.1, (edgeFinset_card_mkFinGraph
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hent.1).1).2).trans
    (hent.2.trans (by simp [crs6Links, hget]))⟩

/-- Consistency with `ShiftingTransforms.graph6_35`. -/
theorem crsGraph6_34_eq_graph6_35 : crsGraph6 34 = graph6_35 := by
  ext a b; rw [graph6_35_adj_iff]
  change (mkFinGraph 6 (crs6Edges 34)).Adj a b ↔ _; revert a b; decide
/-- Consistency with `ShiftingTransforms.graph6_101`. -/
theorem crsGraph6_100_eq_graph6_101 : crsGraph6 100 = graph6_101 := by
  ext a b; rw [graph6_101_adj_iff]
  change (mkFinGraph 6 (crs6Edges 100)).Adj a b ↔ _; revert a b; decide
/-- `6.86` and `6.87` have identical edge lists in `ck.tex:1853-1854`. -/
theorem graph6_86_eq_graph6_87 : graph6_86 = graph6_87 := rfl
/-- `6.87B` (`ck.tex:1855`) is isomorphic to `6.91` via swapping vertices `0` and `1`. -/
def graph6_87BIsoGraph6_91 : graph6_87B ≃g graph6_91 where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := by
    intro a b; change (mkFinGraph 6 (crs6Edges 90)).Adj (Equiv.swap 0 1 a)
      (Equiv.swap 0 1 b) ↔ (mkFinGraph 6 (crs6Edges 112)).Adj a b; revert a b; decide
/-- `5.3` equals `SimpleGraph.pathGraph 3`. -/
theorem graph5_3_eq_pathGraph : graph5_3 = SimpleGraph.pathGraph 3 := by
  ext a b; rw [SimpleGraph.pathGraph_adj]
  change (mkFinGraph 3 (crs5Edges 2)).Adj a b ↔ _; revert a b; decide
/-- `5.7` equals `SimpleGraph.cycleGraph 4`. -/
theorem graph5_7_eq_cycleGraph : graph5_7 = SimpleGraph.cycleGraph 4 := by
  ext a b; rw [SimpleGraph.cycleGraph_adj]
  change (mkFinGraph 4 (crs5Edges 6)).Adj a b ↔ _; revert a b; decide
/-- `5.30` equals `SimpleGraph.pathGraph 5`. -/
theorem graph5_30_eq_pathGraph : graph5_30 = SimpleGraph.pathGraph 5 := by
  ext a b; rw [SimpleGraph.pathGraph_adj]
  change (mkFinGraph 5 (crs5Edges 29)).Adj a b ↔ _; revert a b; decide
/-- `6.106` equals `SimpleGraph.cycleGraph 6`. -/
theorem graph6_106_eq_cycleGraph : graph6_106 = SimpleGraph.cycleGraph 6 := by
  ext a b; rw [SimpleGraph.cycleGraph_adj]
  change (mkFinGraph 6 (crs6Edges 105)).Adj a b ↔ _; revert a b; decide

end AppendixACatalog

/-! ### Part 3: Appendix B Tables (`1s..6s`, `ck.tex:1901-2330`) -/

section AppendixBTables

/-- Verified `5.x` integer soft eigenvector rows from Appendix B (`1s..5s`). -/
@[expose] def appB5Rows : List (Fin 30 × ℤ × List ℤ × Option (List ℕ)) := [
  (2, 1, [-1, 0, 1], none), (7, 1, [0, 0, -1, 1], none), (5, 1, [1, 1, 0, -2], none),
  (27, 1, [1, 1, 0, -1, -1], none), (27, 1, [1, 0, 0, 0, -1], none),
  (27, 1, [1, 1, 1, 0, -3], some [0, 1, 3, 2, 4]), (28, 1, [0, 1, -1, 0, 0], none),
  (22, 1, [0, 0, 0, 1, -1], none), (22, 1, [1, 1, 0, -2, 0], none),
  (17, 1, [1, 1, 0, 1, -3], none), (19, 1, [1, 1, 0, -1, -1], none),
  (13, 1, [1, 1, 0, 1, -3], none), (4, 2, [1, 0, -1, 0], some [1, 0, 3, 2]),
  (6, 2, [1, 0, -1, 0], none), (6, 2, [0, 1, 0, -1], none), (11, 2, [1, 0, -2, 0, 1], none),
  (14, 2, [1, 0, -1, 0, 0], some [0, 1, 3, 2, 4]),
  (14, 2, [1, 0, 1, 0, -2], some [0, 2, 1, 4, 3]), (16, 2, [1, 0, -2, 0, 1], none),
  (17, 2, [0, 1, 0, -1, 0], none), (21, 2, [0, 1, 0, -1, 0], none),
  (21, 2, [1, 0, 0, -1, 0], none), (25, 2, [0, 1, 0, -1, 0], none), (1, 3, [-1, 1, 0], none),
  (5, 3, [-1, 1, 0, 0], none), (10, 3, [0, -1, 0, 0, 1], none), (12, 3, [0, 1, 0, 0, -1], none),
  (15, 3, [-1, 1, 0, -1, 1], some [0, 1, 2, 4, 3]), (16, 3, [0, 1, 0, -1, 0], none),
  (19, 3, [-1, 1, 0, 0, 0], none), (19, 3, [0, 0, 0, -1, 1], none),
  (21, 3, [0, 0, -1, 0, 1], none), (22, 3, [-1, 1, 0, 0, 0], none),
  (24, 3, [-1, 1, 0, 0, 0], none), (4, 4, [1, -2, 1, 0], some [1, 0, 3, 2]),
  (11, 4, [1, 0, 0, 0, -1], none), (13, 4, [0, 1, 0, -1, 0], none),
  (13, 4, [-1, 0, 0, 1, 0], none), (16, 4, [-1, 0, 0, 0, 1], none),
  (17, 4, [-2, 1, 0, 1, 0], none), (18, 4, [0, 1, 0, -1, 0], none),
  (9, 5, [1, -1, 0, 0, 0], none), (9, 5, [0, 1, -1, 0, 0], none), (9, 5, [0, 0, 1, -1, 0], none),
  (9, 5, [0, 0, 0, 1, -1], none), (10, 5, [1, 0, -1, 0, 0], none),
  (10, 5, [0, 0, 1, -1, 0], none), (11, 5, [0, 1, 0, -1, 0], none),
  (12, 5, [1, 0, -2, 1, 0], none), (14, 5, [1, 1, -3, 1, 0], none),
  (14, 5, [0, 0, -1, 1, 0], some [0, 1, 2, 4, 3])]

/-- Verified `6.x` integer soft eigenvector rows from Appendix B (`1s`). -/
@[expose] def appB6Rows1 : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) := [
  (9, 1, [1, 1, 1, 1, 0, -4], none), (18, 1, [1, 1, 1, 1, 0, -4], none),
  (32, 1, [1, 1, 1, 1, 0, -4], none), (35, 1, [2, 2, 2, 0, -3, -3], none),
  (37, 1, [1, 1, 1, 1, 0, -4], none), (52, 1, [0, 0, 0, 0, 1, -1], none),
  (52, 1, [1, 1, 1, 0, -3, 0], none), (55, 1, [1, 1, 1, 1, 0, -4], none),
  (57, 1, [1, 1, 1, 1, 0, -4], none), (60, 1, [2, 2, 2, 0, -3, -3], some [3, 4, 5, 0, 1, 2]),
  (74, 1, [0, 0, 0, 0, 1, -1], none), (74, 1, [1, 1, 0, 1, -3, 0], none),
  (77, 1, [0, 0, 0, 0, 1, -1], none), (78, 1, [1, 1, 0, 0, 0, -2], none),
  (78, 1, [1, 1, 0, -1, -1, 0], none), (91, 1, [1, 1, 0, -1, -1, 0], none),
  (93, 1, [1, 1, 0, -2, 0, 0], none), (93, 1, [3, 3, 0, -2, -2, -2], none),
  (93, 1, [1, -1, 0, 0, 0, 0], some [2, 3, 4, 0, 1, 5]), (94, 1, [1, -1, 0, 0, 0, 0], none),
  (96, 1, [1, 1, 0, -2, 0, 0], none), (98, 1, [1, 0, -1, 0, 0, 0], none),
  (100, 1, [0, 0, 0, 0, 1, -1], none), (105, 1, [0, 1, 1, 0, -1, -1], none),
  (106, 1, [-1, 1, 0, 0, 0, 0], none), (106, 1, [1, 1, -1, -1, 0, 0], none),
  (106, 1, [1, 1, 0, -2, 0, 0], none), (107, 1, [-1, 1, 0, 0, 0, 0], none),
  (107, 1, [-1, 0, 1, 0, 0, 0], none), (108, 1, [-1, 1, 0, 0, 0, 0], none),
  (108, 1, [0, 0, 0, 0, -1, 1], none), (110, 1, [0, 0, 0, 0, -1, 1], none)]
/-- Verified `6.x` integer soft eigenvector rows from Appendix B (`2s`). -/
@[expose] def appB6Rows2 : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) := [
  (4, 2, [1, 1, 0, -3, 0, 1], none), (10, 2, [1, 1, 1, 0, -3, 0], none),
  (12, 2, [1, 0, -1, -1, 0, 1], none), (13, 2, [1, 1, 0, -3, 0, 1], none),
  (20, 2, [1, 0, -1, -1, 0, 1], none), (20, 2, [0, 0, 1, -1, 0, 0], none),
  (28, 2, [1, 1, 1, 0, -3, 0], none), (30, 2, [1, 0, -1, -1, 0, 1], none),
  (32, 2, [-2, 0, 1, 1, 0, 0], none), (36, 2, [1, 0, 0, 0, 0, -1], some [1, 0, 2, 3, 4, 5]),
  (36, 2, [0, 0, 0, -1, 0, 1], some [0, 1, 2, 4, 3, 5]),
  (36, 2, [1, 0, 1, -1, 0, -1], some [1, 0, 2, 4, 3, 5]),
  (39, 2, [0, 0, 0, 0, 1, -1], some [0, 1, 2, 4, 5, 3]), (48, 2, [0, 0, 1, -1, 0, 0], none),
  (48, 2, [1, 0, -1, -1, 0, 1], none), (55, 2, [-1, 1, 0, 0, 0, 0], none),
  (55, 2, [1, 1, 0, -2, 0, 0], none), (56, 2, [-1, 0, 1, 0, 0, 0], none),
  (60, 2, [0, 0, 0, 0, -1, 1], none), (63, 2, [1, 1, 0, -2, 0, 0], none),
  (65, 2, [0, 0, 1, 0, -1, 0], none), (68, 2, [0, 1, 1, -1, -1, 0], none),
  (70, 2, [0, 0, 0, 1, -1, 0], none), (72, 2, [1, 0, 0, 0, 0, -1], none),
  (72, 2, [0, 0, 0, -1, 0, 1], none), (72, 2, [1, 0, 1, -1, 0, -1], none),
  (74, 2, [0, -1, 0, 1, 0, 0], none), (75, 2, [0, 0, -1, 0, 1, 0], none),
  (80, 2, [0, -1, 0, 1, 0, 0], none), (81, 2, [1, 0, -1, 0, -1, 1], none),
  (87, 2, [0, -1, 0, 1, 0, 0], none), (89, 2, [1, 0, 0, -1, 0, 0], none),
  (89, 2, [1, -1, 0, 0, 0, 0], none), (90, 2, [1, 0, -1, 0, 0, 0], none),
  (92, 2, [0, 0, 0, 1, 0, -1], none), (92, 2, [1, -1, -1, 0, 1, 0], none),
  (100, 2, [0, 1, 0, -1, 0, 0], none), (102, 2, [0, 0, 1, -1, 0, 0], none),
  (103, 2, [0, 1, 0, -1, 0, 0], none), (103, 2, [1, 0, -1, 0, -1, 1], none)]
/-- Verified `6.x` integer soft eigenvector rows from Appendix B (`3s`). -/
@[expose] def appB6Rows3 : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) := [
  (2, 3, [-1, 0, 2, 0, 0, -1], none), (5, 3, [0, -1, 0, 1, 0, 0], none),
  (5, 3, [0, -1, 0, -1, 0, 2], none), (7, 3, [0, -2, 0, 0, 1, 1], none),
  (10, 3, [1, 0, -1, 0, 0, 0], none), (15, 3, [0, 1, 0, -1, 0, 0], none),
  (15, 3, [0, -1, 0, -1, 0, 2], none), (16, 3, [0, 2, 0, -1, -1, 0], none),
  (16, 3, [1, 0, -2, 0, 0, 1], none), (18, 3, [1, 0, 0, -1, 0, 0], none),
  (24, 3, [0, 0, 0, -1, 0, 1], none), (28, 3, [1, 0, -1, 0, 0, 0], none),
  (31, 3, [0, 1, 0, -1, 0, 0], some [0, 2, 1, 4, 3, 5]), (31, 3, [1, 0, -1, 0, 0, 0], none),
  (35, 3, [0, 0, 0, 0, 1, -1], none), (37, 3, [1, 0, -1, 0, 0, 0], none),
  (37, 3, [0, 1, 0, -1, 0, 0], none), (38, 3, [1, 0, 0, -1, 0, 0], none),
  (50, 3, [1, 1, 0, -1, -1, 0], none), (50, 3, [0, 0, 1, -1, 1, -1], some [0, 1, 2, 3, 5, 4]),
  (51, 3, [0, 1, 0, 1, 0, -2], none), (51, 3, [1, 0, 1, 0, -2, 0], none),
  (51, 3, [1, 0, -1, 0, 0, 0], none), (51, 3, [0, 1, 0, -1, 0, 0], none),
  (57, 3, [-1, 1, 1, -1, 0, 0], none), (60, 3, [0, -1, 1, 0, 0, 0], none),
  (61, 3, [0, 0, 0, 0, -1, 1], none), (62, 3, [0, 1, 0, -1, 0, 0], none),
  (69, 3, [0, -1, 1, 1, -1, 0], none), (69, 3, [-1, 0, 1, 1, 0, -1], none),
  (73, 3, [-1, 0, 1, -1, 0, 1], none), (73, 3, [0, 0, 0, -1, 0, 1], some [0, 3, 1, 5, 2, 4]),
  (73, 3, [-1, 0, 1, 0, 0, 0], some [0, 1, 3, 4, 2, 5]), (78, 3, [-1, 1, 0, 0, 0, 0], none),
  (78, 3, [0, 0, 0, -1, 1, 0], none), (82, 3, [-1, 1, 0, 0, 0, 0], none),
  (83, 3, [-1, 0, 1, 0, 0, 0], some [0, 2, 1, 3, 4, 5]),
  (83, 3, [0, 0, 0, -1, 0, 1], some [0, 1, 2, 4, 3, 5]), (87, 3, [0, 0, 0, 0, -1, 1], none),
  (90, 3, [0, -1, 0, 1, 0, 0], none), (91, 3, [1, -1, 0, 1, -1, 0], none),
  (91, 3, [0, 1, -1, 0, 1, -1], none), (93, 3, [0, 0, 0, 0, 1, -1], some [4, 5, 0, 1, 2, 3]),
  (96, 3, [0, 0, 0, 0, 1, -1], some [4, 5, 0, 1, 2, 3]),
  (98, 3, [1, -2, 1, 2, -2, 0], some [0, 1, 2, 4, 3, 5]), (98, 3, [0, 0, 0, 0, 1, -1], none),
  (99, 3, [1, -2, 1, 1, -1, 0], none), (99, 3, [0, 0, 0, 0, 1, -1], none),
  (105, 3, [-1, 0, 1, -1, 0, 1], none), (105, 3, [-1, 1, 0, -1, 1, 0], none)]
/-- Verified `6.x` integer soft eigenvector rows from Appendix B (`4s`). -/
@[expose] def appB6Rows4 : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) := [
  (8, 4, [0, 0, -1, 1, 0, 0], some [0, 1, 2, 4, 5, 3]),
  (8, 4, [0, 0, -1, 1, 0, 0], some [0, 1, 2, 4, 5, 3]),
  (8, 4, [0, 0, -1, 1, 0, 0], some [0, 1, 2, 4, 5, 3]), (12, 4, [0, 0, -1, 1, 0, 0], none),
  (12, 4, [-1, 0, 0, 0, 0, 1], none), (13, 4, [0, 0, -1, 0, 1, 0], none),
  (15, 4, [-1, 0, 1, 0, 0, 0], none), (17, 4, [-1, 0, -1, 1, 0, 1], none),
  (17, 4, [1, 0, 0, 0, 0, -1], some [1, 0, 2, 3, 5, 4]), (20, 4, [1, 0, 0, 0, 0, -1], none),
  (23, 4, [1, 0, 0, 0, 0, -1], none), (28, 4, [0, 0, 0, 1, 0, -1], none),
  (30, 4, [-1, 0, -1, 1, 0, 1], none), (30, 4, [1, 0, 0, 0, 0, -1], none),
  (32, 4, [0, 0, -1, 1, 0, 0], none), (34, 4, [0, -1, 1, 0, 0, 0], none),
  (35, 4, [0, -1, 1, 0, 0, 0], none), (35, 4, [0, 1, -1, 0, 0, 0], none),
  (40, 4, [0, 0, 0, 1, 0, -1], some [0, 1, 2, 3, 5, 4]),
  (47, 4, [1, -1, 1, 0, -1, 0], some [3, 0, 1, 2, 4, 5]),
  (47, 4, [0, 0, 0, 1, 0, -1], some [3, 0, 1, 2, 4, 5]), (48, 4, [0, -1, 0, 0, 1, 0], none),
  (52, 4, [-1, 1, 0, 0, 0, 0], none), (52, 4, [0, 1, -1, 0, 0, 0], none),
  (52, 4, [0, -1, 1, 0, 0, 0], none), (54, 4, [-1, 0, 1, 0, 0, 0], none),
  (54, 4, [0, -1, 1, 0, 0, 0], none), (60, 4, [0, 0, 0, -2, 1, 1], none),
  (61, 4, [-1, 1, 0, 0, 0, 0], some [2, 0, 3, 1, 4, 5]), (63, 4, [-1, 1, 0, 0, 0, 0], none),
  (64, 4, [0, -1, 1, 0, 0, 0], none), (70, 4, [1, -1, 1, 0, -1, 0], some [0, 1, 2, 3, 5, 4]),
  (72, 4, [0, 1, 0, 0, -1, 0], none), (74, 4, [-2, 1, 0, 1, 0, 0], none),
  (77, 4, [0, -1, 0, 1, 0, 0], none), (79, 4, [0, 0, -1, 0, 1, 0], none),
  (80, 4, [-2, 1, 0, 1, 0, 0], none), (81, 4, [0, -1, 0, 1, 0, 0], none),
  (92, 4, [1, -1, 1, 0, -1, 0], none)]
/-- Verified `6.x` integer soft eigenvector rows from Appendix B (`5s`). -/
@[expose] def appB6Rows5 : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) := [
  (2, 5, [1, 0, 0, 0, 0, -1], none), (4, 5, [-1, 1, 0, 0, 0, 0], none),
  (4, 5, [1, 1, 0, 0, 0, -2], none), (7, 5, [0, 0, 0, 0, 1, -1], none),
  (7, 5, [1, 0, 0, -1, 0, 0], some [1, 2, 4, 5, 0, 3]), (9, 5, [1, -1, 0, 0, 0, 0], none),
  (9, 5, [-1, 1, -1, 1, 0, 0], none), (9, 5, [1, -1, -1, 1, 0, 0], none),
  (10, 5, [1, 1, 0, 0, 0, -2], some [0, 5, 1, 2, 3, 4]), (11, 5, [1, -1, 0, 0, 0, 0], none),
  (13, 5, [1, 1, 0, 0, 0, -2], none), (13, 5, [1, -1, 0, 0, 0, 0], none),
  (16, 5, [-1, 0, 0, 1, -1, 1], none), (16, 5, [0, 0, 0, 1, -1, 0], none),
  (18, 5, [-1, 1, 1, -1, 0, 0], none), (18, 5, [0, 1, -1, 0, 0, 0], none),
  (19, 5, [1, 0, -2, 1, 0, 0], none), (19, 5, [0, 0, -1, 1, 0, 0], none),
  (22, 5, [0, 1, 0, 0, -1, 0], some [0, 1, 2, 3, 5, 4]),
  (22, 5, [-1, 0, -1, 1, 0, 1], some [1, 0, 2, 4, 3, 5]), (25, 5, [0, 0, 0, 1, 0, -1], none),
  (28, 5, [1, -2, 1, 0, 0, 0], none), (29, 5, [1, -1, 0, 1, -1, 0], none),
  (31, 5, [0, 1, 0, 0, 0, -1], none), (32, 5, [1, -3, 1, 1, 0, 0], none),
  (33, 5, [0, 1, 0, -1, 0, 0], none), (34, 5, [1, 0, 0, -1, 0, 0], none),
  (37, 5, [1, -1, 1, -1, 0, 0], none), (38, 5, [1, -2, 0, 1, 0, 0], none),
  (43, 5, [-1, 0, 1, -1, 0, 1], none), (44, 5, [0, 0, 1, -1, 0, 0], some [0, 1, 2, 4, 3, 5]),
  (50, 5, [0, 0, 1, -1, 1, -1], none), (55, 5, [1, 1, -3, 1, 0, 0], none),
  (56, 5, [0, -1, 0, 1, 0, 0], none), (69, 5, [-1, 0, 1, -1, 0, 1], none)]
/-- Verified `6.x` integer soft eigenvector rows from Appendix B (`6s`). -/
@[expose] def appB6Rows6 : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) := [
  (0, 6, [1, -1, 0, 0, 0, 0], none), (0, 6, [1, 0, -1, 0, 0, 0], none),
  (0, 6, [1, 0, 0, -1, 0, 0], none), (0, 6, [1, 1, -2, 0, 0, 0], none),
  (1, 6, [1, -1, 0, 0, 0, 0], some [2, 0, 1, 3, 4, 5]),
  (1, 6, [1, 0, -1, 0, 0, 0], some [1, 0, 2, 3, 4, 5]),
  (1, 6, [1, 0, 0, -1, 0, 0], some [1, 0, 2, 4, 3, 5]),
  (2, 6, [1, -2, 0, 1, 0, 0], some [2, 0, 4, 1, 3, 5]), (2, 6, [0, 1, 0, 0, -1, 0], none),
  (3, 6, [1, -2, 0, 1, 0, 0], none), (3, 6, [0, 1, 0, 0, -1, 0], none),
  (4, 6, [0, 0, 1, 0, -1, 0], none), (5, 6, [1, 1, 0, 0, 0, -2], some [0, 2, 1, 3, 5, 4]),
  (5, 6, [1, 0, -1, 0, 0, 0], none), (6, 6, [0, 1, 0, 0, -1, 0], none),
  (10, 6, [1, 1, 1, -4, 1, 0], none), (15, 6, [1, 0, 1, 0, -2, 0], none),
  (36, 6, [1, 0, 0, -1, 0, 0], none)]
/-- Combined verified `6.x` integer soft eigenvector rows from Appendix B (`1s..6s`). -/
@[expose] def appB6Rows : List (Fin 113 × ℤ × List ℤ × Option (List ℕ)) :=
  appB6Rows1 ++ appB6Rows2 ++ appB6Rows3 ++ appB6Rows4 ++ appB6Rows5 ++ appB6Rows6

/-- Decidable check for one Appendix B `5.x` row. -/
@[expose] def checkAppB5Row (r : Fin 30 × ℤ × List ℤ × Option (List ℕ)) : Bool :=
  let n := crs5Nodes r.1; let v' := applyPermVec r.2.2.1 r.2.2.2
  checkOptPerm n r.2.2.2 && r.2.2.1.length == n &&
    checkIntLapEig n (crs5Edges r.1) r.2.1 v' && v'.length == n && v'.any (· == 0)

/-- Decidable check for one Appendix B `6.x` row. -/
@[expose] def checkAppB6Row (r : Fin 113 × ℤ × List ℤ × Option (List ℕ)) : Bool :=
  let v' := applyPermVec r.2.2.1 r.2.2.2
  checkOptPerm 6 r.2.2.2 && r.2.2.1.length == 6 &&
    checkIntLapEig 6 (crs6Edges r.1) r.2.1 v' && v'.length == 6 && v'.any (· == 0)

private lemma appB5Rows_check : appB5Rows.all checkAppB5Row = true := by decide
private lemma appB6Rows1_check : appB6Rows1.all checkAppB6Row = true := by decide
private lemma appB6Rows2_check : appB6Rows2.all checkAppB6Row = true := by decide
private lemma appB6Rows3_check : appB6Rows3.all checkAppB6Row = true := by decide
private lemma appB6Rows4_check : appB6Rows4.all checkAppB6Row = true := by decide
private lemma appB6Rows5_check : appB6Rows5.all checkAppB6Row = true := by decide
private lemma appB6Rows6_check : appB6Rows6.all checkAppB6Row = true := by decide

private lemma appB6Rows_check : appB6Rows.all checkAppB6Row = true := by
  simp only [appB6Rows, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨appB6Rows1_check, appB6Rows2_check⟩, appB6Rows3_check⟩,
    appB6Rows4_check⟩, appB6Rows5_check⟩, appB6Rows6_check⟩

/-- Every valid `5.x` integer row in Appendix B (`Tables tab3, tab4, tab5, tab6b, tab7`)
affords a genuine `λ`-soft Laplacian eigenvector on `crsGraph5 r.1` (composed with the explicit
vertex permutation `permOfOptList` when Appendix B renumbers vertices). -/
theorem appB5Rows_valid (r : Fin 30 × ℤ × List ℤ × Option (List ℕ)) (hr : r ∈ appB5Rows) :
    IsLapEigenvector (crsGraph5 r.1) (r.2.1 : ℝ)
      (intVecReal (crs5Nodes r.1) r.2.2.1 ∘ permOfOptList (crs5Nodes r.1) r.2.2.2) ∧
    IsLambdaSoftGraph (crsGraph5 r.1) (r.2.1 : ℝ) := by
  have h := List.all_eq_true.mp appB5Rows_check r hr
  simp only [checkAppB5Row, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hopt, _⟩, heig⟩, hlen⟩, hz⟩ := h
  exact ⟨isLapEigenvector_perm_of_checkInt hopt heig,
    isLambdaSoftGraph_of_checkInt heig (by simp [hlen, hz])⟩

/-- Every valid `6.x` integer row in Appendix B (`Tables tab3a, tab3b, tab8, tab6a, tab7a, tab8a`)
affords a genuine `λ`-soft Laplacian eigenvector on `crsGraph6 r.1` (composed with the explicit
vertex permutation `permOfOptList` when Appendix B renumbers vertices). -/
theorem appB6Rows_valid (r : Fin 113 × ℤ × List ℤ × Option (List ℕ)) (hr : r ∈ appB6Rows) :
    IsLapEigenvector (crsGraph6 r.1) (r.2.1 : ℝ)
      (intVecReal 6 r.2.2.1 ∘ permOfOptList 6 r.2.2.2) ∧
    IsLambdaSoftGraph (crsGraph6 r.1) (r.2.1 : ℝ) := by
  have h := List.all_eq_true.mp appB6Rows_check r hr
  simp only [checkAppB6Row, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hopt, _⟩, heig⟩, hlen⟩, hz⟩ := h
  exact ⟨isLapEigenvector_perm_of_checkInt hopt heig,
    isLambdaSoftGraph_of_checkInt heig (by simp [hlen, hz])⟩

/-- Any graph-eigenvalue pair `(k, lam)` present in `appB5Rows` is `lam`-soft. -/
theorem isLambdaSoftGraph_crsGraph5_of_exists (k : Fin 30) (lam : ℤ)
    (h : appB5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam) = true) :
    IsLambdaSoftGraph (crsGraph5 k) (lam : ℝ) := by
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp h
  rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hm : r.1 = k ∧ r.2.1 = lam) with
    ⟨rfl, rfl⟩
  exact (appB5Rows_valid r hr).2

/-- Any graph-eigenvalue pair `(idx, lam)` present in `appB6Rows` is `lam`-soft. -/
theorem isLambdaSoftGraph_crsGraph6_of_exists (idx : Fin 113) (lam : ℤ)
    (h : appB6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam) = true) :
    IsLambdaSoftGraph (crsGraph6 idx) (lam : ℝ) := by
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp h
  rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hm : r.1 = idx ∧ r.2.1 = lam) with
    ⟨rfl, rfl⟩
  exact (appB6Rows_valid r hr).2

end AppendixBTables

/-! ### Part 4: Appendix B Discrepancies, `6.31` Family, and All-Soft-Node Entries -/

section AppendixBDiscrepancies

private lemma not_isLapEigenvector_of_sum_ne_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : ℝ} (hlam : lam ≠ 0) {x : V → ℝ} (hsum : ∑ v : V, x v ≠ 0) :
    ¬ IsLapEigenvector G lam x :=
  fun hx ↦ hsum (hx.sum_eq_zero hlam)

private lemma lap_list_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {lam : ℝ} {x : Fin n → ℝ} (i : Fin n) (l : List (Fin n)) (hl : l.Nodup)
    (hmem : ∀ j : Fin n, G.Adj i j ↔ j ∈ l)
    (heq : (l.map fun j ↦ x i - x j).sum = lam * x i) :
    (G.lapMatrix ℝ *ᵥ x) i = (lam • x) i := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul, ← heq,
    ← List.sum_toFinset _ hl]
  congr 1; ext j; simp [hmem j]

private lemma sum_sub_eq_of_decide {n : ℕ} {G : SimpleGraph (Fin n)}
    {lam : ℝ} {x : Fin n → ℝ} (hx : IsLapEigenvector G lam x) (i : Fin n)
    (l : List (Fin n)) (hl : l.Nodup) (hmem : ∀ j : Fin n, G.Adj i j ↔ j ∈ l) :
    (l.map fun j ↦ x i - x j).sum = lam * x i := by
  classical
  rw [← List.sum_toFinset _ hl, ← hx.sum_neighborFinset_sub_eq i]
  congr 1; ext j; simp [hmem j]

private lemma fin5_funext_zero {x : Fin 5 → ℝ}
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) (h4 : x 4 = 0) : x = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

private lemma fin6_funext_zero {x : Fin 6 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0) : x = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

private lemma isSoftNode_fin6_of_check {es : List (ℕ × ℕ)} {lam : ℤ} {v : List ℤ}
    (hchk : checkIntLapEig 6 es lam v = true) (s : Fin 6) (hs : (v.getD s.1 0 == 0) = true) :
    IsSoftNode (mkFinGraph 6 es) (lam : ℝ) s := by
  rw [isSoftNode_iff]
  exact ⟨intVecReal 6 v, isLapEigenvector_of_checkInt hchk, by
    simp only [intVecReal_apply]; exact_mod_cast beq_iff_eq.mp hs⟩

private lemma discrepancy_fin {n : ℕ} {es : List (ℕ × ℕ)} {lam : ℤ} (hlam : (lam : ℝ) ≠ 0)
    (v_bad : Fin n → ℝ) (hsum : ∑ i : Fin n, v_bad i ≠ 0) (v_good_l : List ℤ)
    (v_good : Fin n → ℝ) (hchk : checkIntLapEig n es lam v_good_l = true)
    (hz : (v_good_l.length == n && v_good_l.any (· == 0)) = true)
    (hveq : intVecReal n v_good_l = v_good) :
    (∀ p : Equiv.Perm (Fin n),
      ¬ IsLapEigenvector (mkFinGraph n es) (lam : ℝ) (fun i ↦ v_bad (p i))) ∧
    IsLapEigenvector (mkFinGraph n es) (lam : ℝ) v_good ∧
    IsLambdaSoftGraph (mkFinGraph n es) (lam : ℝ) :=
  ⟨fun p ↦ not_isLapEigenvector_of_sum_ne_zero hlam (by rwa [Equiv.sum_comp p v_bad]),
   hveq ▸ isLapEigenvector_of_checkInt hchk, isLambdaSoftGraph_of_checkInt hchk hz⟩

/-- Appendix B discrepancy (`ck.tex:2036`, `tab3b`): `2` is not a Laplacian eigenvalue of
`graph6_74` (hence `graph6_74` is neither a `2`-graph nor `2`-soft). -/
theorem graph6_74_not_isLambdaGraph_two :
    ¬ IsLambdaGraph graph6_74 2 ∧ ¬ IsLambdaSoftGraph graph6_74 2 := by
  have hnot : ¬ IsLambdaGraph graph6_74 2 := by
    rw [isLambdaGraph_def]; rintro ⟨x, hx⟩
    have h0 := sum_sub_eq_of_decide hx 0 [1, 3, 5] (by decide) (by decide)
    have h1 := sum_sub_eq_of_decide hx 1 [0, 2, 4] (by decide) (by decide)
    have h2 := sum_sub_eq_of_decide hx 2 [1, 3] (by decide) (by decide)
    have h3 := sum_sub_eq_of_decide hx 3 [0, 2, 4] (by decide) (by decide)
    have h4 := sum_sub_eq_of_decide hx 4 [1, 3, 5] (by decide) (by decide)
    have h5 := sum_sub_eq_of_decide hx 5 [0, 4] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0 h1 h2 h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4 h5
    exact hx.ne_zero (fin6_funext_zero (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith))
  exact ⟨hnot, fun hs ↦ hnot hs.isLambdaGraph⟩

/-- Appendix B discrepancy (`ck.tex:2045`, `tab3b`): `(-1, 1, 1, 1, -1, -1)` is a `2`-eigenvector
of `graph6_92` (`IsLambdaGraph graph6_92 2`), but the `2`-eigenspace is 1-dimensional with no zero
coordinate, so `¬ IsLambdaSoftGraph graph6_92 2`. -/
theorem graph6_92_two_eigenvector_and_not_soft :
    IsLapEigenvector graph6_92 2 ![-1, 1, 1, 1, -1, -1] ∧
      IsLambdaGraph graph6_92 2 ∧ ¬ IsLambdaSoftGraph graph6_92 2 := by
  have heig : IsLapEigenvector graph6_92 2 ![-1, 1, 1, 1, -1, -1] := by
    have h := isLapEigenvector_of_checkInt (n := 6) (es := crs6Edges 91) (lam := 2)
      (v := [-1, 1, 1, 1, -1, -1]) (by decide)
    rwa [show intVecReal 6 [-1, 1, 1, 1, -1, -1] = ![-1, 1, 1, 1, -1, -1] by
      ext i; fin_cases i <;> simp [intVecReal]] at h
  have hnot : ¬ IsLambdaSoftGraph graph6_92 2 := by
    rw [isLambdaSoftGraph_iff]; rintro ⟨x, hx, s, hxs⟩
    have h0 := sum_sub_eq_of_decide hx 0 [1, 5] (by decide) (by decide)
    have h1 := sum_sub_eq_of_decide hx 1 [0, 2] (by decide) (by decide)
    have h2 := sum_sub_eq_of_decide hx 2 [1, 3, 5] (by decide) (by decide)
    have h3 := sum_sub_eq_of_decide hx 3 [2, 4] (by decide) (by decide)
    have h4 := sum_sub_eq_of_decide hx 4 [3, 5] (by decide) (by decide)
    have h5 := sum_sub_eq_of_decide hx 5 [0, 2, 4] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0 h1 h2 h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4 h5
    have ⟨h1', h2', h3', h4', h5'⟩ : x 1 = -x 0 ∧ x 2 = -x 0 ∧ x 3 = -x 0 ∧ x 4 = x 0 ∧
        x 5 = x 0 := ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hx0 : x 0 = 0 := by fin_cases s <;> dsimp at hxs <;> linarith
    exact hx.ne_zero (fin6_funext_zero hx0 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith))
  refine ⟨heig, ?_, hnot⟩; rw [isLambdaGraph_def]; exact ⟨_, heig⟩

/-- Appendix B discrepancy (`ck.tex:2069`, `tab5`): the printed vector `(-1, 0, 0, -1, 0)` for
`5.13` (`λ = 3`) has nonzero sum `-2` and fails under every permutation, while `(-1, 0, 0, 1, 0)`
proves `IsLambdaSoftGraph graph5_13 3`. -/
theorem graph5_13_printed_fails_and_repaired :
    (∀ p : Equiv.Perm (Fin 5),
      ¬ IsLapEigenvector graph5_13 3 (fun i ↦ (![-1, 0, 0, -1, 0] : Fin 5 → ℝ) (p i))) ∧
    IsLapEigenvector graph5_13 3 ![-1, 0, 0, 1, 0] ∧ IsLambdaSoftGraph graph5_13 3 :=
  discrepancy_fin (by norm_num) ![-1, 0, 0, -1, 0] (by norm_num [Fin.sum_univ_five])
    [-1, 0, 0, 1, 0] ![-1, 0, 0, 1, 0] (by decide) (by decide)
    (by ext i; fin_cases i <;> simp [intVecReal])

/-- Appendix B discrepancy (`ck.tex:2197`, `tab6a`): the printed vector `(-1, 0, 0, 0, 0, -1)`
for `6.49` (`λ = 4`) fails under every permutation, while `(-1, 0, 0, 0, 0, 1)` proves
`IsLambdaSoftGraph graph6_49 4`. -/
theorem graph6_49_printed_fails_and_repaired :
    (∀ p : Equiv.Perm (Fin 6),
      ¬ IsLapEigenvector graph6_49 4 (fun i ↦ (![-1, 0, 0, 0, 0, -1] : Fin 6 → ℝ) (p i))) ∧
    IsLapEigenvector graph6_49 4 ![-1, 0, 0, 0, 0, 1] ∧ IsLambdaSoftGraph graph6_49 4 :=
  discrepancy_fin (by norm_num) ![-1, 0, 0, 0, 0, -1] (by norm_num [Fin.sum_univ_six])
    [-1, 0, 0, 0, 0, 1] ![-1, 0, 0, 0, 0, 1] (by decide) (by decide)
    (by ext i; fin_cases i <;> simp [intVecReal])

/-- Appendix B discrepancy (`ck.tex:2322`, `tab8a`): the printed vector `(1, 1, 0, -1, 1, 0)` for
`6.9` (`λ = 6`) fails under every permutation, while `(-1, 1, 0, -1, 1, 0)` proves
`IsLambdaSoftGraph graph6_9 6`. -/
theorem graph6_9_printed_fails_and_repaired :
    (∀ p : Equiv.Perm (Fin 6),
      ¬ IsLapEigenvector graph6_9 6 (fun i ↦ (![1, 1, 0, -1, 1, 0] : Fin 6 → ℝ) (p i))) ∧
    IsLapEigenvector graph6_9 6 ![-1, 1, 0, -1, 1, 0] ∧ IsLambdaSoftGraph graph6_9 6 :=
  discrepancy_fin (by norm_num) ![1, 1, 0, -1, 1, 0] (by norm_num [Fin.sum_univ_six])
    [-1, 1, 0, -1, 1, 0] ![-1, 1, 0, -1, 1, 0] (by decide) (by decide)
    (by ext i; fin_cases i <;> simp [intVecReal])

/-- Exact 2-parameter `4`-soft family `(0, a, b, -b, -a, 0)` on `graph6_31` explaining the
floating-point eigenvector `(0, -0.6586, -0.2574, 0.2574, 0.6586, 0)` in `tab6a`
(`ck.tex:2187`). -/
theorem graph6_31_four_soft_family (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsLapEigenvector graph6_31 4 ![0, a, b, -b, -a, 0] ∧ IsLambdaSoftGraph graph6_31 4 := by
  let x : Fin 6 → ℝ := ![0, a, b, -b, -a, 0]
  have heig : IsLapEigenvector graph6_31 4 x := by
    rw [isLapEigenvector_iff]
    refine ⟨fun h ↦ hab.elim (fun ha ↦ ha (by simpa [x] using congr_fun h 1))
      fun hb ↦ hb (by simpa [x] using congr_fun h 2), ?_⟩
    ext i; fin_cases i
    · exact lap_list_eq 0 [1, 4, 5] (by decide) (by decide) (by simp [x])
    · exact lap_list_eq 1 [0, 2, 3, 5] (by decide) (by decide) (by dsimp [x]; simp; ring)
    · exact lap_list_eq 2 [1, 3, 4] (by decide) (by decide) (by dsimp [x]; simp; ring)
    · exact lap_list_eq 3 [1, 2, 4] (by decide) (by decide) (by dsimp [x]; simp; ring)
    · exact lap_list_eq 4 [0, 2, 3, 5] (by decide) (by decide) (by dsimp [x]; simp; ring)
    · exact lap_list_eq 5 [0, 1, 4] (by decide) (by decide) (by simp [x])
  rw [isLambdaSoftGraph_iff]; exact ⟨heig, x, heig, 0, by simp [x]⟩

/-- All-vertex softness for `graph6_69` at `λ = 4` (`"1 arbitrary zero"`, `ck.tex:2207`). -/
theorem graph6_69_all_isSoftNode_four (s : Fin 6) : IsSoftNode graph6_69 4 s := by
  have h1 : checkIntLapEig 6 (crs6Edges 68) 4 [0, -1, 1, -1, 1, 0] = true := by decide
  have h2 : checkIntLapEig 6 (crs6Edges 68) 4 [-1, 0, 0, 0, 0, 1] = true := by decide
  fin_cases s <;> first | exact isSoftNode_fin6_of_check h1 _ (by decide) |
    exact isSoftNode_fin6_of_check h2 _ (by decide)

/-- All-vertex softness for `graph6_8` at `λ = 6` (`"1 arbitrarily placed 0"`, `ck.tex:2321`). -/
theorem graph6_8_all_isSoftNode_six (s : Fin 6) : IsSoftNode graph6_8 6 s := by
  have h1 : checkIntLapEig 6 (crs6Edges 7) 6 [1, 0, -2, 1, 0, 0] = true := by decide
  have h2 : checkIntLapEig 6 (crs6Edges 7) 6 [0, 1, -3, 0, 1, 1] = true := by decide
  have h3 : checkIntLapEig 6 (crs6Edges 7) 6 [3, -2, 0, 3, -2, -2] = true := by decide
  fin_cases s <;> first | exact isSoftNode_fin6_of_check h1 _ (by decide) |
    exact isSoftNode_fin6_of_check h2 _ (by decide) |
    exact isSoftNode_fin6_of_check h3 _ (by decide)

/-- All-vertex softness for `graph6_13` at `λ = 6` (`"1 arbitrarily placed 0"`, `ck.tex:2324`). -/
theorem graph6_13_all_isSoftNode_six (s : Fin 6) : IsSoftNode graph6_13 6 s := by
  have h1 : checkIntLapEig 6 (crs6Edges 12) 6 [0, -1, 0, 0, 1, 0] = true := by decide
  have h2 : checkIntLapEig 6 (crs6Edges 12) 6 [1, -4, 1, 1, 0, 1] = true := by decide
  have h3 : checkIntLapEig 6 (crs6Edges 12) 6 [-1, 0, -1, -1, 4, -1] = true := by decide
  fin_cases s <;> first | exact isSoftNode_fin6_of_check h1 _ (by decide) |
    exact isSoftNode_fin6_of_check h2 _ (by decide) |
    exact isSoftNode_fin6_of_check h3 _ (by decide)

end AppendixBDiscrepancies

/-! ### Part 5: Section 6.10 Irrational Soft Graphs (`5.16, 5.21, 5.24, 5.30`) -/

section IrrationalSoftGraphs

private lemma quad_int_ne_zero (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 1) (m : ℤ) :
    m ^ 2 + a * m + b ≠ 0 := by
  intro h; have hmod : (m * m + a * m + b) % 2 = 0 := by rw [← sq m]; simp [h]
  rw [Int.add_emod, Int.add_emod (m * m), Int.mul_emod, Int.mul_emod a m] at hmod
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    (rw [hm, ha, hb] at hmod; norm_num at hmod)

private lemma quad_real_ne_zero (a b : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 1) (m : ℤ) :
    (m : ℝ) ^ 2 + (a : ℝ) * (m : ℝ) + (b : ℝ) ≠ 0 := by
  exact_mod_cast quad_int_ne_zero a b ha hb m

private lemma irrational_div_two {p : ℕ} {r : ℝ} (hr : (p : ℝ) = r) (hp : Nat.Prime p)
    (a b : ℤ) (hb : b ≠ 0) : Irrational (((a : ℝ) + (b : ℝ) * Real.sqrt r) / 2) := by
  subst hr
  rw [show ((a : ℝ) + (b : ℝ) * Real.sqrt p) / 2 =
      (((a : ℚ) / 2 : ℚ) : ℝ) + (((b : ℚ) / 2 : ℚ) : ℝ) * Real.sqrt p by push_cast; ring,
    irrational_ratCast_add_iff, irrational_ratCast_mul_iff]
  exact ⟨div_ne_zero (Int.cast_ne_zero.mpr hb) two_ne_zero, hp.irrational_sqrt⟩

private lemma fin5_eq_zero_of_all_eq {x : Fin 5 → ℝ} {s : Fin 5} (hxs : x s = 0)
    (hc : ∀ i : Fin 5, x i = x 0) : x = 0 := by
  have hx0 : x 0 = 0 := (hc s).symm.trans hxs; ext i; exact (hc i).trans hx0

/-- Isomorphism `SimpleGraph.coneGraph (SimpleGraph.pathGraph 4) ≃g graph5_16` (`ck.tex:1563`). -/
def graph5_16IsoConeGraph : SimpleGraph.coneGraph (SimpleGraph.pathGraph 4) ≃g graph5_16 where
  toFun | none => 2 | some 0 => 1 | some 1 => 0 | some 2 => 4 | some 3 => 3
  invFun | 0 => some 1 | 1 => some 0 | 2 => none | 3 => some 3 | 4 => some 2
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    rintro (_ | i) (_ | j)
    · simp
    · simp only [SimpleGraph.coneGraph_adj]; revert j; decide
    · simp only [SimpleGraph.coneGraph_adj]; revert i; decide
    · simp only [SimpleGraph.coneGraph_adj, SimpleGraph.pathGraph_adj]; revert i j; decide

private lemma pathGraph4_lapEigenvector_quad {mu : ℝ} (hmu : mu ^ 2 - 4 * mu + 2 = 0) :
    IsLapEigenvector (SimpleGraph.pathGraph 4) mu ![1, 1 - mu, mu - 1, -1] := by
  classical
  rw [isLapEigenvector_iff]; refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩; ext i
  fin_cases i
  · exact lap_list_eq 0 [1] (by decide) (by decide) (by simp)
  · exact lap_list_eq 1 [0, 2] (by decide) (by decide) (by dsimp; simp; linear_combination hmu)
  · exact lap_list_eq 2 [1, 3] (by decide) (by decide) (by dsimp; simp; linear_combination -hmu)
  · exact lap_list_eq 3 [2] (by decide) (by decide) (by dsimp; simp; ring)

/-- Section 6.10 (`Table tab7aa`, `ck.tex:1536-1537, 1552, 1563`): `graph5_16` is `3`-soft and
has irrational soft eigenvalues `3 - √2` and `3 + √2` obtained from `coneGraph (pathGraph 4)`. -/
theorem graph5_16_soft_spectrum :
    IsLambdaSoftGraph graph5_16 3 ∧
    IsLapEigenvector graph5_16 (3 - Real.sqrt 2)
      ![Real.sqrt 2 - 1, 1, 0, -1, 1 - Real.sqrt 2] ∧
    IsLapEigenvector graph5_16 (3 + Real.sqrt 2)
      ![-(Real.sqrt 2 + 1), 1, 0, -1, Real.sqrt 2 + 1] ∧
    IsLambdaSoftGraph graph5_16 (3 - Real.sqrt 2) ∧
    IsLambdaSoftGraph graph5_16 (3 + Real.sqrt 2) ∧
    Irrational (3 - Real.sqrt 2) ∧ Irrational (3 + Real.sqrt 2) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp2 : IsLapEigenvector (SimpleGraph.pathGraph 4) 2 ![1, -1, -1, 1] := by
    classical
    rw [isLapEigenvector_iff]; refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩
    ext i; fin_cases i
    · exact lap_list_eq 0 [1] (by decide) (by decide) (by dsimp; norm_num)
    · exact lap_list_eq 1 [0, 2] (by decide) (by decide) (by dsimp; norm_num)
    · exact lap_list_eq 2 [1, 3] (by decide) (by decide) (by dsimp; norm_num)
    · exact lap_list_eq 3 [2] (by decide) (by decide) (by dsimp; norm_num)
  have hc3 : IsLapEigenvector graph5_16 3
      (coneSoftVec ![1, -1, -1, 1] ∘ graph5_16IsoConeGraph.symm) := by
    convert (isLapEigenvector_coneGraph hp2 (by norm_num)).comp_iso
      graph5_16IsoConeGraph.symm using 1; norm_num
  have hsub_ne : (2 - Real.sqrt 2) ≠ 0 := fun h ↦ by nlinarith [show Real.sqrt 2 = 2 by linarith]
  have hcone : ∀ {s : ℝ} (hs : s ^ 2 = 2) (hne : 2 + s ≠ 0),
      IsLapEigenvector graph5_16 (3 + s) ![-1 - s, 1, 0, -1, 1 + s] := by
    intro s hs hne
    convert (isLapEigenvector_coneGraph (pathGraph4_lapEigenvector_quad
      (by linear_combination hs : (2 + s) ^ 2 - 4 * (2 + s) + 2 = 0))
      hne).comp_iso graph5_16IsoConeGraph.symm using 1
    · ring
    · ext i; fin_cases i <;> simp [graph5_16IsoConeGraph] <;> ring
  have hc_sub : IsLapEigenvector graph5_16 (3 - Real.sqrt 2)
      ![Real.sqrt 2 - 1, 1, 0, -1, 1 - Real.sqrt 2] := by
    convert hcone (s := -Real.sqrt 2) (by linear_combination hsq2)
      (by simpa [sub_eq_add_neg] using hsub_ne) using 1
    ext i; fin_cases i <;> simp <;> ring
  have hc_add : IsLapEigenvector graph5_16 (3 + Real.sqrt 2)
      ![-(Real.sqrt 2 + 1), 1, 0, -1, Real.sqrt 2 + 1] := by
    convert hcone (s := Real.sqrt 2) hsq2 (by positivity) using 1
    ext i; fin_cases i <;> simp <;> ring
  refine ⟨?_, hc_sub, hc_add, ?_, ?_,
    (irrational_natCast_sub_iff (n := 3)).mpr irrational_sqrt_two,
    (irrational_natCast_add_iff (n := 3)).mpr irrational_sqrt_two⟩ <;> rw [isLambdaSoftGraph_iff]
  · exact ⟨_, hc3, 2, by simp [graph5_16IsoConeGraph]⟩
  · exact ⟨_, hc_sub, 2, by simp⟩
  · exact ⟨_, hc_add, 2, by simp⟩

private lemma pathGraph5_lapEigenvector_quad {mu : ℝ} (hmu : mu ^ 2 - 3 * mu + 1 = 0) :
    IsLapEigenvector (SimpleGraph.pathGraph 5) mu ![1, 1 - mu, 0, mu - 1, -1] := by
  classical
  rw [isLapEigenvector_iff]; refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩; ext i
  fin_cases i
  · exact lap_list_eq 0 [1] (by decide) (by decide) (by simp)
  · exact lap_list_eq 1 [0, 2] (by decide) (by decide) (by dsimp; simp; linear_combination hmu)
  · exact lap_list_eq 2 [1, 3] (by decide) (by decide) (by simp)
  · exact lap_list_eq 3 [2, 4] (by decide) (by decide) (by dsimp; simp; linear_combination -hmu)
  · exact lap_list_eq 4 [3] (by decide) (by decide) (by dsimp; simp; ring)

/-- Section 6.10 (`Table tab7aa`, `ck.tex:1542-1543`): `graph5_30` (`pathGraph 5`) admits
irrational soft eigenvalues `(3 ± √5)/2` with soft node at `2`, and has no integer soft
eigenvalue. Note `tab7aa` copy-pasted `5.21`'s eigenvector onto `5.30`. -/
theorem graph5_30_soft_spectrum :
    IsLapEigenvector graph5_30 ((3 + Real.sqrt 5) / 2)
      ![1, (-1 - Real.sqrt 5) / 2, 0, (1 + Real.sqrt 5) / 2, -1] ∧
    IsLapEigenvector graph5_30 ((3 - Real.sqrt 5) / 2)
      ![1, (-1 + Real.sqrt 5) / 2, 0, (1 - Real.sqrt 5) / 2, -1] ∧
    IsLambdaSoftGraph graph5_30 ((3 + Real.sqrt 5) / 2) ∧
    IsLambdaSoftGraph graph5_30 ((3 - Real.sqrt 5) / 2) ∧
    Irrational ((3 + Real.sqrt 5) / 2) ∧ Irrational ((3 - Real.sqrt 5) / 2) ∧
    (∀ m : ℤ, ¬ IsLambdaSoftGraph graph5_30 (m : ℝ)) := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlam : ∀ {s : ℝ} (hs : s ^ 2 = 5), IsLapEigenvector graph5_30 ((3 + s) / 2)
      ![1, (-1 - s) / 2, 0, (1 + s) / 2, -1] := by
    intro s hs; rw [graph5_30_eq_pathGraph]
    convert pathGraph5_lapEigenvector_quad (by linear_combination (1 / 4 : ℝ) * hs :
      ((3 + s) / 2) ^ 2 - 3 * ((3 + s) / 2) + 1 = 0) using 1
    ext i; fin_cases i <;> simp <;> ring
  have h1 := hlam hsq5
  have h2 : IsLapEigenvector graph5_30 ((3 - Real.sqrt 5) / 2)
      ![1, (-1 + Real.sqrt 5) / 2, 0, (1 - Real.sqrt 5) / 2, -1] := by
    convert hlam (s := -Real.sqrt 5) (by linear_combination hsq5) using 1
    ext i; fin_cases i <;> simp; ring
  have hnoint : ∀ m : ℤ, ¬ IsLambdaSoftGraph graph5_30 (m : ℝ) := by
    intro m hm; rw [isLambdaSoftGraph_iff] at hm; rcases hm with ⟨x, hx, s, hxs⟩
    have h0 := sum_sub_eq_of_decide hx 0 [1] (by decide) (by decide)
    have h1' := sum_sub_eq_of_decide hx 1 [0, 2] (by decide) (by decide)
    have h2' := sum_sub_eq_of_decide hx 2 [1, 3] (by decide) (by decide)
    have h3 := sum_sub_eq_of_decide hx 3 [2, 4] (by decide) (by decide)
    have h4 := sum_sub_eq_of_decide hx 4 [3] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0 h1' h2'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3 h4
    by_cases hm0 : m = 0
    · subst hm0; simp only [Int.cast_zero, zero_mul] at h0 h1' h2' h3 h4
      exact hx.ne_zero (fin5_eq_zero_of_all_eq hxs fun i ↦ by fin_cases i <;> simp <;> linarith)
    · have hx04 : x 0 = x 4 := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination (2 - (m : ℝ)) * (h0 - h4) + (h1' - h3) :
        ((m : ℝ) ^ 2 + ((-3 : ℤ) : ℝ) * (m : ℝ) + (1 : ℤ)) * (x 0 - x 4) = 0)).resolve_left
        (quad_real_ne_zero (-3) 1 (by decide) (by decide) m))
      have hx13 : x 1 = x 3 := by linear_combination h4 - h0 + (1 - (m : ℝ)) * hx04
      have hsum0 : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := (mul_eq_zero.mp (by
        linear_combination -(h0 + h1' + h2' + h3 + h4) :
        (m : ℝ) * (x 0 + x 1 + x 2 + x 3 + x 4) = 0)).resolve_left (Int.cast_ne_zero.mpr hm0)
      have hx0 : x 0 = 0 := (mul_eq_zero.mp (by
        linear_combination hsum0 + hx04 + hx13 + (4 - (m : ℝ)) * h0 + h1' :
        ((m : ℝ) ^ 2 + ((-5 : ℤ) : ℝ) * (m : ℝ) + (5 : ℤ)) * x 0 = 0)).resolve_left
        (quad_real_ne_zero (-5) 5 (by decide) (by decide) m)
      have hx1 : x 1 = 0 := by linear_combination -h0 + (1 - (m : ℝ)) * hx0
      have hx2 : x 2 = 0 := by linear_combination -h1' - hx0 + (2 - (m : ℝ)) * hx1
      exact hx.ne_zero (fin5_funext_zero hx0 hx1 hx2 (by linarith) (by linarith))
  refine ⟨h1, h2, (isLambdaSoftGraph_iff _).mpr ⟨_, h1, 2, by simp⟩,
    (isLambdaSoftGraph_iff _).mpr ⟨_, h2, 2, by simp⟩,
    by simpa using irrational_div_two (p := 5) (by norm_num) (by decide) 3 1 one_ne_zero,
    by simpa [sub_eq_add_neg] using
      irrational_div_two (p := 5) (by norm_num) (by decide) 3 (-1) (by decide), hnoint⟩

/-- Isomorphism `(SimpleGraph.pathGraph 5 ⊔ mkFinGraph 5 [(0, 4), (1, 3)]) ≃g graph5_21`
(repaired from `ck.tex:1564`). -/
def graph5_21IsoPathSup :
    (SimpleGraph.pathGraph 5 ⊔ mkFinGraph 5 [(0, 4), (1, 3)]) ≃g graph5_21 where
  toFun | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1
  invFun | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.sup_adj, SimpleGraph.pathGraph_adj]; revert a b; decide

/-- Section 6.10 (`Table tab7aa`, `ck.tex:1538-1539, 1553, 1564`): `graph5_21` is obtained from
`pathGraph 5` by adding the alternate perfect matching `{(0, 4), (1, 3)}`, shifting `(3 ± √5)/2`
to `(7 ± √5)/2` (with soft node at `3`), and has no integer soft eigenvalue. -/
theorem graph5_21_soft_spectrum :
    IsLapEigenvector graph5_21 ((7 + Real.sqrt 5) / 2)
      ![1, -1, (1 + Real.sqrt 5) / 2, 0, (-1 - Real.sqrt 5) / 2] ∧
    IsLapEigenvector graph5_21 ((7 - Real.sqrt 5) / 2)
      ![1, -1, (1 - Real.sqrt 5) / 2, 0, (-1 + Real.sqrt 5) / 2] ∧
    IsLambdaSoftGraph graph5_21 ((7 + Real.sqrt 5) / 2) ∧
    IsLambdaSoftGraph graph5_21 ((7 - Real.sqrt 5) / 2) ∧
    Irrational ((7 + Real.sqrt 5) / 2) ∧ Irrational ((7 - Real.sqrt 5) / 2) ∧
    (∀ m : ℤ, ¬ IsLambdaSoftGraph graph5_21 (m : ℝ)) := by
  let M : SimpleGraph (Fin 5) := mkFinGraph 5 [(0, 4), (1, 3)]
  have hdisj : Disjoint (SimpleGraph.pathGraph 5) M := by
    rw [disjoint_iff]; ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, SimpleGraph.pathGraph_adj, iff_false]
    revert a b; decide
  have halt : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → IsAlternatePerfectMatching M ![a, b, 0, -b, -a] := by
    intro a b ha hb; rw [isAlternatePerfectMatching_iff]
    refine ⟨fun v hv ↦ ?_, fun v hv w hadj ↦ ?_, fun i j hadj ↦ ?_⟩
    · fin_cases v
      · exact ⟨4, by decide, fun w hw ↦ by revert w hw; decide⟩
      · exact ⟨3, by decide, fun w hw ↦ by revert w hw; decide⟩
      · simp at hv
      · exact ⟨1, by decide, fun w hw ↦ by revert w hw; decide⟩
      · exact ⟨0, by decide, fun w hw ↦ by revert w hw; decide⟩
    · fin_cases v
      · exact absurd (by simpa using hv) ha
      · exact absurd (by simpa using hv) hb
      · exfalso; revert w hadj; decide
      · exact absurd (by simpa using hv) (neg_ne_zero.mpr hb)
      · exact absurd (by simpa using hv) (neg_ne_zero.mpr ha)
    · fin_cases i <;> fin_cases j <;> first | (exfalso; revert hadj; decide) | simp
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb1 : (-1 - Real.sqrt 5) / 2 ≠ 0 := by linarith [Real.sqrt_nonneg 5]
  have hb2 : (-1 + Real.sqrt 5) / 2 ≠ 0 := fun h ↦ by nlinarith [show Real.sqrt 5 = 1 by linarith]
  have hsup : ∀ {s : ℝ} (hs : s ^ 2 = 5) (hb : (-1 - s) / 2 ≠ 0),
      IsLapEigenvector graph5_21 ((7 + s) / 2) ![1, -1, (1 + s) / 2, 0, (-1 - s) / 2] := by
    intro s hs hb
    have hp : IsLapEigenvector (SimpleGraph.pathGraph 5) ((3 + s) / 2)
        ![1, (-1 - s) / 2, 0, -((-1 - s) / 2), -1] := by
      convert pathGraph5_lapEigenvector_quad (by linear_combination (1 / 4 : ℝ) * hs :
        ((3 + s) / 2) ^ 2 - 3 * ((3 + s) / 2) + 1 = 0) using 1
      ext i; fin_cases i <;> simp <;> ring
    convert (isLapEigenvector_sup_of_isAlternatePerfectMatching hp
      (halt 1 _ one_ne_zero hb) hdisj).comp_iso graph5_21IsoPathSup.symm using 1
    · ring
    · ext i; fin_cases i <;> simp [graph5_21IsoPathSup]; ring
  have hs1 := hsup hsq5 hb1
  have hs2 : IsLapEigenvector graph5_21 ((7 - Real.sqrt 5) / 2)
      ![1, -1, (1 - Real.sqrt 5) / 2, 0, (-1 + Real.sqrt 5) / 2] := by
    convert hsup (s := -Real.sqrt 5) (by linear_combination hsq5)
      (by simpa [sub_eq_add_neg] using hb2) using 1
    ext i; fin_cases i <;> simp; ring
  have hnoint : ∀ m : ℤ, ¬ IsLambdaSoftGraph graph5_21 (m : ℝ) := by
    intro m hm; rw [isLambdaSoftGraph_iff] at hm; rcases hm with ⟨x, hx, s, hxs⟩
    have h0 := sum_sub_eq_of_decide hx 0 [1, 4] (by decide) (by decide)
    have h1' := sum_sub_eq_of_decide hx 1 [0, 2] (by decide) (by decide)
    have h2' := sum_sub_eq_of_decide hx 2 [1, 3, 4] (by decide) (by decide)
    have h3 := sum_sub_eq_of_decide hx 3 [2, 4] (by decide) (by decide)
    have h4 := sum_sub_eq_of_decide hx 4 [0, 2, 3] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0 h1' h2'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3 h4
    by_cases hm0 : m = 0
    · subst hm0; simp only [Int.cast_zero, zero_mul] at h0 h1' h2' h3 h4
      exact hx.ne_zero (fin5_eq_zero_of_all_eq hxs fun i ↦ by fin_cases i <;> simp <;> linarith)
    · have hx01 : x 0 = x 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination (4 - (m : ℝ)) * (h0 - h1') - (h2' - h4) :
        ((m : ℝ) ^ 2 + ((-7 : ℤ) : ℝ) * (m : ℝ) + (11 : ℤ)) * (x 0 - x 1) = 0)).resolve_left
        (quad_real_ne_zero (-7) 11 (by decide) (by decide) m))
      have hx24 : x 2 = x 4 := by linear_combination h0 - h1' - (3 - (m : ℝ)) * hx01
      have hsum0 : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := (mul_eq_zero.mp (by
        linear_combination -(h0 + h1' + h2' + h3 + h4) :
        (m : ℝ) * (x 0 + x 1 + x 2 + x 3 + x 4) = 0)).resolve_left (Int.cast_ne_zero.mpr hm0)
      have hx0 : x 0 = 0 := (mul_eq_zero.mp (by
        linear_combination (2 - (m : ℝ)) * (hsum0 + hx01 + hx24) - (h3 - hx24) +
          2 * (3 - (m : ℝ)) * (h0 - hx24 - hx01) :
        (2 : ℝ) * ((m : ℝ) ^ 2 + ((-5 : ℤ) : ℝ) * (m : ℝ) + (5 : ℤ)) * x 0 = 0)).resolve_left
        (mul_ne_zero two_ne_zero (quad_real_ne_zero (-5) 5 (by decide) (by decide) m))
      have hx1 : x 1 = 0 := by linarith
      have hx4 : x 4 = 0 := by linear_combination -h0 + (2 - (m : ℝ)) * hx0 - hx1
      exact hx.ne_zero (fin5_funext_zero hx0 hx1 (by linarith) (by linarith) hx4)
  refine ⟨hs1, hs2, (isLambdaSoftGraph_iff _).mpr ⟨_, hs1, 3, by simp⟩,
    (isLambdaSoftGraph_iff _).mpr ⟨_, hs2, 3, by simp⟩,
    by simpa using irrational_div_two (p := 5) (by norm_num) (by decide) 7 1 one_ne_zero,
    by simpa [sub_eq_add_neg] using
      irrational_div_two (p := 5) (by norm_num) (by decide) 7 (-1) (by decide), hnoint⟩

/-- Section 6.10 (`Table tab7aa`, `ck.tex:1540-1541, 1553`): `graph5_24` has irrational soft
eigenvalues `(5 ± √13)/2` with soft node at `4`, and has no integer soft eigenvalue. -/
theorem graph5_24_soft_spectrum :
    IsLapEigenvector graph5_24 ((5 - Real.sqrt 13) / 2)
      ![1, (-3 + Real.sqrt 13) / 2, (3 - Real.sqrt 13) / 2, -1, 0] ∧
    IsLapEigenvector graph5_24 ((5 + Real.sqrt 13) / 2)
      ![1, (-3 - Real.sqrt 13) / 2, (3 + Real.sqrt 13) / 2, -1, 0] ∧
    IsLambdaSoftGraph graph5_24 ((5 - Real.sqrt 13) / 2) ∧
    IsLambdaSoftGraph graph5_24 ((5 + Real.sqrt 13) / 2) ∧
    Irrational ((5 - Real.sqrt 13) / 2) ∧ Irrational ((5 + Real.sqrt 13) / 2) ∧
    (∀ m : ℤ, ¬ IsLambdaSoftGraph graph5_24 (m : ℝ)) := by
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hquad : ∀ mu : ℝ, mu ^ 2 - 5 * mu + 3 = 0 →
      IsLapEigenvector graph5_24 mu ![1, 1 - mu, mu - 1, -1, 0] := by
    intro mu hmu; rw [isLapEigenvector_iff]
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩; ext i; fin_cases i
    · exact lap_list_eq 0 [1] (by decide) (by decide) (by simp)
    · exact lap_list_eq 1 [0, 2, 4] (by decide) (by decide)
        (by dsimp; simp; linear_combination hmu)
    · exact lap_list_eq 2 [1, 3, 4] (by decide) (by decide)
        (by dsimp; simp; linear_combination -hmu)
    · exact lap_list_eq 3 [2] (by decide) (by decide) (by dsimp; simp; ring)
    · exact lap_list_eq 4 [1, 2] (by decide) (by decide) (by simp)
  have h1 : IsLapEigenvector graph5_24 ((5 - Real.sqrt 13) / 2)
      ![1, (-3 + Real.sqrt 13) / 2, (3 - Real.sqrt 13) / 2, -1, 0] := by
    convert hquad _ (by linear_combination (1 / 4 : ℝ) * hsq13 :
      ((5 - Real.sqrt 13) / 2) ^ 2 - 5 * ((5 - Real.sqrt 13) / 2) + 3 = 0) using 1
    ext i; fin_cases i <;> simp <;> ring
  have h2 : IsLapEigenvector graph5_24 ((5 + Real.sqrt 13) / 2)
      ![1, (-3 - Real.sqrt 13) / 2, (3 + Real.sqrt 13) / 2, -1, 0] := by
    convert hquad _ (by linear_combination (1 / 4 : ℝ) * hsq13 :
      ((5 + Real.sqrt 13) / 2) ^ 2 - 5 * ((5 + Real.sqrt 13) / 2) + 3 = 0) using 1
    ext i; fin_cases i <;> simp <;> ring
  have hnoint : ∀ m : ℤ, ¬ IsLambdaSoftGraph graph5_24 (m : ℝ) := by
    intro m hm; rw [isLambdaSoftGraph_iff] at hm; rcases hm with ⟨x, hx, s, hxs⟩
    have h0 := sum_sub_eq_of_decide hx 0 [1] (by decide) (by decide)
    have h1' := sum_sub_eq_of_decide hx 1 [0, 2, 4] (by decide) (by decide)
    have h2' := sum_sub_eq_of_decide hx 2 [1, 3, 4] (by decide) (by decide)
    have h3 := sum_sub_eq_of_decide hx 3 [2] (by decide) (by decide)
    have h4 := sum_sub_eq_of_decide hx 4 [1, 2] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h0 h1' h2'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3 h4
    by_cases hm0 : m = 0
    · subst hm0; simp only [Int.cast_zero, zero_mul] at h0 h1' h2' h3 h4
      exact hx.ne_zero (fin5_eq_zero_of_all_eq hxs fun i ↦ by fin_cases i <;> simp <;> linarith)
    · have hx03 : x 0 = x 3 := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination (4 - (m : ℝ)) * (h0 - h3) + (h1' - h2') :
        ((m : ℝ) ^ 2 + ((-5 : ℤ) : ℝ) * (m : ℝ) + (3 : ℤ)) * (x 0 - x 3) = 0)).resolve_left
        (quad_real_ne_zero (-5) 3 (by decide) (by decide) m))
      have hx12 : x 1 = x 2 := by linear_combination h3 - h0 + (1 - (m : ℝ)) * hx03
      have hsum0 : x 0 + x 1 + x 2 + x 3 + x 4 = 0 := (mul_eq_zero.mp (by
        linear_combination -(h0 + h1' + h2' + h3 + h4) :
        (m : ℝ) * (x 0 + x 1 + x 2 + x 3 + x 4) = 0)).resolve_left (Int.cast_ne_zero.mpr hm0)
      have hx0 : x 0 = 0 := (mul_eq_zero.mp (by
        linear_combination (2 - (m : ℝ)) * (hsum0 + hx03 + hx12) - (h4 - hx12) +
          2 * (3 - (m : ℝ)) * h0 :
        (2 : ℝ) * ((m : ℝ) ^ 2 + ((-5 : ℤ) : ℝ) * (m : ℝ) + (5 : ℤ)) * x 0 = 0)).resolve_left
        (mul_ne_zero two_ne_zero (quad_real_ne_zero (-5) 5 (by decide) (by decide) m))
      have hx1 : x 1 = 0 := by linear_combination -h0 + (1 - (m : ℝ)) * hx0
      exact hx.ne_zero (fin5_funext_zero hx0 hx1 (by linarith) (by linarith) (by linarith))
  refine ⟨h1, h2, (isLambdaSoftGraph_iff _).mpr ⟨_, h1, 4, by simp⟩,
    (isLambdaSoftGraph_iff _).mpr ⟨_, h2, 4, by simp⟩,
    by simpa [sub_eq_add_neg] using
      irrational_div_two (p := 13) (by norm_num) (by decide) 5 (-1) (by decide),
    by simpa using irrational_div_two (p := 13) (by norm_num) (by decide) 5 1 one_ne_zero, hnoint⟩

end IrrationalSoftGraphs

end Papers.arxiv_2301_08369
