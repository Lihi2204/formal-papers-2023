module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.FjordChains

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Fjord Grid Polygons and Validity

Constructs the general two-fjord full-grid polygon family `fjordVertices n p q` and
`fjordPolygon n p q` for `5 ≤ n` and `1 ≤ p, q ≤ n - 3`, proves that it defines a valid
simple `IsGridPolygon n`, computes its exact squared edge-length sum `fjordFormula n p q`,
and transfers this lower bound to `seqA n`.

## Main declarations

* `Papers.arxiv_2311_03011.fjordVertices`: explicit $n^2$-vertex cycle of the fjord polygon.
* `Papers.arxiv_2311_03011.fjordPolygon`: embedded `Polygon` on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2311_03011.isGridPolygon_fjordPolygon`: simplicity and full-grid coverage.
* `Papers.arxiv_2311_03011.cycleSqSum_fjordVertices`: exact sum identity `fjordFormula n p q`.
* `Papers.arxiv_2311_03011.fjordFormula_le_seqA`: lower bound `fjordFormula n p q ≤ seqA n`.

## Source correspondence

* `full-grid.tex` Section 3.1 (`lines 288-319`) and Section 3.2
  Proposition 2 (`\label{antras}`, `lines 320-333`).

## Formalization Notes

* None in the general fjord construction and exact sum formula for `5 ≤ n`, `1 ≤ p, q ≤ n - 3`.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Vertex cycle and embedded fjord polygon -/

/-- Explicit vertex cycle of the general two-fjord full-grid polygon on $\mathcal{A}_n$. -/
def fjordVertices (n p q : ℕ) : List (ℤ × ℤ) :=
  [(1, 1), (1, 2), (1, 3), (1, 4)] ++
    (List.range' 5 (2 * n - 7)).flatMap (fun c ↦
      let Lc := diagPts n p q c; let Lc1 := diagPts n p q (c + 1)
      let s := if c ≤ 5 then 0 else fjordJ n p q (c - 1) - 1
      let j := fjordJ n p q c; let e := Lc.length - j
      (Lc.drop (s + 1)).take (e - s) ++
        ((List.range j).flatMap fun i ↦
          (match Lc1[i]? with | some a => [a] | none => []) ++
            if i + 1 < j then
              match Lc[e + i + 1]? with | some b => [b] | none => []
            else [])) ++
    [((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))] ++
    (List.range' (q + 1) (n - 1 - q)).reverse.map (fun y : ℕ ↦ ((n : ℤ), (y : ℤ))) ++
    ((List.range q).reverse.flatMap fun i : ℕ ↦
      [((n : ℤ) - 1, (n : ℤ) - q + i)] ++
        if 0 < i then [((n : ℤ), 1 + (i : ℤ))] else []) ++
    [((n : ℤ), 1)] ++
    ((List.range p).reverse.flatMap fun i : ℕ ↦ [(2 + (i : ℤ), 2), ((n : ℤ) - p + i, 1)]) ++
    (List.range' 2 (n - p - 2)).reverse.map (fun x : ℕ ↦ ((x : ℤ), 1))

/-- Definitional equation for `fjordVertices`. -/
lemma fjordVertices_def (n p q : ℕ) :
    fjordVertices n p q =
      [(1, 1), (1, 2), (1, 3), (1, 4)] ++
        (List.range' 5 (2 * n - 7)).flatMap (fun c ↦
          let Lc := diagPts n p q c; let Lc1 := diagPts n p q (c + 1)
          let s := if c ≤ 5 then 0 else fjordJ n p q (c - 1) - 1
          let j := fjordJ n p q c; let e := Lc.length - j
          (Lc.drop (s + 1)).take (e - s) ++
            ((List.range j).flatMap fun i ↦
              (match Lc1[i]? with | some a => [a] | none => []) ++
                if i + 1 < j then
                  match Lc[e + i + 1]? with | some b => [b] | none => []
                else [])) ++
        [((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))] ++
        (List.range' (q + 1) (n - 1 - q)).reverse.map (fun y : ℕ ↦ ((n : ℤ), (y : ℤ))) ++
        ((List.range q).reverse.flatMap fun i : ℕ ↦
          [((n : ℤ) - 1, (n : ℤ) - q + i)] ++
            if 0 < i then [((n : ℤ), 1 + (i : ℤ))] else []) ++
        [((n : ℤ), 1)] ++
        ((List.range p).reverse.flatMap fun i : ℕ ↦ [(2 + (i : ℤ), 2), ((n : ℤ) - p + i, 1)]) ++
        (List.range' 2 (n - p - 2)).reverse.map (fun x : ℕ ↦ ((x : ℤ), 1)) := by rfl

private lemma fjordVertices_eq_parts (n p q : ℕ) :
    fjordVertices n p q =
      [(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q ++
        fjordTopRight n q ++ fjordRight n q ++ fjordBottom n p := by
  have hstep : (fun c ↦
      let Lc := diagPts n p q c; let Lc1 := diagPts n p q (c + 1)
      let s := if c ≤ 5 then 0 else fjordJ n p q (c - 1) - 1
      let j := fjordJ n p q c; let e := Lc.length - j
      (Lc.drop (s + 1)).take (e - s) ++
        ((List.range j).flatMap fun i ↦
          (match Lc1[i]? with | some a => [a] | none => []) ++
            if i + 1 < j then
              match Lc[e + i + 1]? with | some b => [b] | none => []
            else [])) = fjordDiagStep n p q := by
    funext c
    simp only [fjordDiagStep_def, fjordStartIdx_def, List.range_eq_range']; rfl
  simp only [fjordVertices, fjordDiagLoop_def, fjordTopRight_def, fjordRight_def,
    fjordBottom_def, List.append_assoc, hstep]

/-- The embedded fjord polygon on `EuclideanSpace ℝ (Fin 2)` for a length proof `hlen`. -/
noncomputable def fjordPolygon (n p q : ℕ) (hlen : (fjordVertices n p q).length = n * n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (n * n) :=
  gridPolygon (listToCycle (fjordVertices n p q) hlen)

/-- Definitional equation for `fjordPolygon`. -/
lemma fjordPolygon_def (n p q : ℕ) (hlen : (fjordVertices n p q).length = n * n) :
    fjordPolygon n p q hlen = gridPolygon (listToCycle (fjordVertices n p q) hlen) := by rfl

/-- Evaluation of `fjordPolygon` at index `i`. -/
@[simp]
lemma fjordPolygon_apply (n p q : ℕ) (hlen : (fjordVertices n p q).length = n * n)
    (i : Fin (n * n)) :
    fjordPolygon n p q hlen i = gridPoint (listToCycle (fjordVertices n p q) hlen i) := by
  rw [fjordPolygon_def, gridPolygon_apply]

/-! ### `Nodup`, `gridFinset` coverage, edge validity, and `IsGridPolygon` -/

private lemma list_getLast_congr {α : Type*} {xs ys : List α} (h : xs = ys)
    (hx : xs ≠ []) (hy : ys ≠ []) : xs.getLast hx = ys.getLast hy := by subst h; rfl

/-- The vertex list `fjordVertices n p q` has exact length `n * n`. -/
lemma fjordVertices_length {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) : (fjordVertices n p q).length = n * n := by
  have h1 := (init_diagLoop_perm hn hp1 hpn hq1 hqn).length_eq
  have h2 : (fjordTopRight n q).length = n - q + 1 := by
    rw [fjordTopRight_def, List.length_append, List.length_map, List.length_reverse,
      List.length_range']
    simp; omega
  have h3 : (((List.range' 5 (2 * n - 6)).flatMap (diagPts n p q)).length : ℤ) =
      (n : ℤ) ^ 2 - 2 * n - 2 - p - q := by
    rw [List.length_flatMap, sum_map_range'_eq_sum_Ico,
      show 5 + (2 * n - 6) = 2 * n - 1 by omega, Nat.cast_sum]
    exact sum_Ico_diagPts_length hn hp1 hpn hq1 hqn
  have hZ : ((fjordVertices n p q).length : ℤ) = (n : ℤ) * n := by
    rw [fjordVertices_eq_parts]
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
    rw [show 1 + (1 + (1 + (1 + 0))) + (fjordDiagLoop n p q).length =
        3 + ((List.range' 5 (2 * n - 6)).flatMap (diagPts n p q)).length from by omega,
      h2, fjordRight_length n q hq1, fjordBottom_length n p hpn]
    push_cast; rw [h3]; zify [show q ≤ n by omega, show 2 ≤ n + p by omega]; ring
  exact_mod_cast hZ

private lemma init_diagLoop_props {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    ([(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q).Nodup ∧
      ∀ pt ∈ [(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q,
        pt ∈ gridFinset n ∧
          ((pt = (1, 1) ∨ pt = (1, 2) ∨ pt = (1, 3)) ∨
            (pt.1 ≤ n - 1 ∧ 2 ≤ pt.2 ∧ 5 ≤ pt.1 + pt.2 ∧ pt.1 + pt.2 ≤ 2 * n - 2 ∧
              ¬ (pt.2 = 2 ∧ 2 ≤ pt.1 ∧ pt.1 ≤ p + 1) ∧
              ¬ (pt.1 = n - 1 ∧ (n : ℤ) - q ≤ pt.2 ∧ pt.2 ≤ n - 1))) := by
  have hperm := init_diagLoop_perm hn hp1 hpn hq1 hqn
  have hnd_diag : ((List.range' 5 (2 * n - 6)).flatMap (diagPts n p q)).Nodup := by
    rw [List.nodup_flatMap]; refine ⟨fun c hc ↦ ?_, ?_⟩
    · rw [List.mem_range'] at hc; rcases hc with ⟨k, _, rfl⟩
      exact diagPts_nodup hn hp1 hpn hq1 hqn (by omega) (by omega)
    · refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ hne ↦
        List.disjoint_iff_ne.mpr fun a ha b hb heq ↦ ?_) List.nodup_range'
      subst heq; rw [List.mem_range'] at hc₁ hc₂
      rcases hc₁ with ⟨k₁, _, rfl⟩; rcases hc₂ with ⟨k₂, _, rfl⟩
      have h1 := (mem_diagPts_props hn hp1 hpn hq1 hqn (by omega) (by omega) ha).2.2.2.1
      have h2 := (mem_diagPts_props hn hp1 hpn hq1 hqn (by omega) (by omega) hb).2.2.2.1
      omega
  have hnd_rhs : ([(1, 1), (1, 2), (1, 3)] ++
      (List.range' 5 (2 * n - 6)).flatMap (diagPts n p q)).Nodup := by
    rw [List.nodup_append]; refine ⟨by decide, hnd_diag, fun a ha b hb heq ↦ ?_⟩
    subst heq; rw [List.mem_flatMap] at hb; rcases hb with ⟨c, hc, hbc⟩
    rw [List.mem_range'] at hc; rcases hc with ⟨k, _, rfl⟩
    have hsum := (mem_diagPts_props hn hp1 hpn hq1 hqn (by omega) (by omega) hbc).2.2.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  refine ⟨hperm.nodup_iff.mpr hnd_rhs, fun pt hpt ↦ ?_⟩
  rw [hperm.mem_iff, List.mem_append] at hpt
  rcases hpt with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact ⟨mem_gridFinset_iff.mpr ⟨le_rfl, by omega, by omega, by omega⟩, Or.inl (by simp)⟩
  · rw [List.mem_flatMap] at h; rcases h with ⟨c, hc, hpt⟩
    rw [List.mem_range'] at hc; rcases hc with ⟨k, _, rfl⟩
    obtain ⟨hg, hx, hy, _, hnb, hnr⟩ :=
      mem_diagPts_props hn hp1 hpn hq1 hqn (by omega) (by omega) hpt
    exact ⟨hg, Or.inr ⟨hx, hy, by omega, by omega, hnb, hnr⟩⟩

/-- Every vertex of `fjordVertices n p q` is distinct. -/
lemma fjordVertices_nodup {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) : (fjordVertices n p q).Nodup := by
  obtain ⟨hnd_diag, hmem_diag⟩ := init_diagLoop_props hn hp1 hpn hq1 hqn
  obtain ⟨hnd_tr, hmem_tr, _⟩ := topRightChain_props hn hqn
  obtain ⟨hnd_r, hmem_r, _⟩ := rightChain_props hn hq1 hqn
  obtain ⟨hnd_b, hmem_b, _⟩ := bottomChain_props hn hp1 hpn
  have h12 : (([(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q) ++
      fjordTopRight n q).Nodup := by
    rw [List.nodup_append]; refine ⟨hnd_diag, hnd_tr, fun a ha b hb heq ↦ ?_⟩
    subst heq
    rcases (hmem_diag _ ha).2 with (rfl | rfl | rfl) | h <;>
      rcases (hmem_tr _ hb).2 with htr | htr
    · simp only [Prod.mk.injEq] at htr; omega
    · omega
    · simp only [Prod.mk.injEq] at htr; omega
    · omega
    · simp only [Prod.mk.injEq] at htr; omega
    · omega
    · rw [htr] at h; omega
    · omega
  have h123 : ((([(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q) ++
      fjordTopRight n q) ++ fjordRight n q).Nodup := by
    rw [List.nodup_append]; refine ⟨h12, hnd_r, fun a ha b hb heq ↦ ?_⟩
    subst heq; rw [List.mem_append] at ha
    rcases ha with ha | ha
    · rcases (hmem_diag _ ha).2 with (rfl | rfl | rfl) | h <;>
        rcases (hmem_r _ hb).2 with hr1 | hr2 <;> first | exact h.2.2.2.2.2 hr1 | omega
    · rcases (hmem_tr _ ha).2 with rfl | htr <;> rcases (hmem_r _ hb).2 with hr1 | hr2 <;> omega
  have h1234 : (((([(1, 1), (1, 2), (1, 3), (1, 4)] ++ fjordDiagLoop n p q) ++
      fjordTopRight n q) ++ fjordRight n q) ++ fjordBottom n p).Nodup := by
    rw [List.nodup_append]; refine ⟨h123, hnd_b, fun a ha b hb heq ↦ ?_⟩
    subst heq; rw [List.mem_append, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · rcases (hmem_diag _ ha).2 with (rfl | rfl | rfl) | h <;>
        rcases (hmem_b _ hb).2 with hb1 | hb2 <;> first | exact h.2.2.2.2.1 hb1 | omega
    · rcases (hmem_tr _ ha).2 with rfl | htr <;> rcases (hmem_b _ hb).2 with hb1 | hb2 <;> omega
    · rcases (hmem_r _ ha).2 with hr1 | hr2 <;> rcases (hmem_b _ hb).2 with hb1 | hb2 <;> omega
  rw [fjordVertices_eq_parts]; simpa only [List.append_assoc] using h1234

/-- Every vertex of `fjordVertices n p q` lies in `gridFinset n`. -/
lemma mem_fjordVertices_gridFinset {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) : ∀ pt ∈ fjordVertices n p q, pt ∈ gridFinset n := by
  have hmem_diag := (init_diagLoop_props hn hp1 hpn hq1 hqn).2
  have hmem_tr := (topRightChain_props hn hqn).2.1
  have hmem_r := (rightChain_props hn hq1 hqn).2.1
  have hmem_b := (bottomChain_props hn hp1 hpn).2.1
  intro pt hpt; rw [fjordVertices_eq_parts] at hpt; simp only [List.mem_append] at hpt
  rcases hpt with (((h | h) | h) | h) | h
  · exact (hmem_diag pt (List.mem_append_left _ h)).1
  · exact (hmem_diag pt (List.mem_append_right _ h)).1
  · exact (hmem_tr pt h).1
  · exact (hmem_r pt h).1
  · exact (hmem_b pt h).1

private lemma fjordVertices_cycle_split {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    cycleEdges (fjordVertices n p q) =
      chainEdges fjordInit ++
        (List.range' 5 (2 * n - 7)).flatMap (fun c ↦ chainEdges (diagChain n p q c)) ++
        chainEdges (topRightChain n q) ++ chainEdges (rightChain n q) ++
        chainEdges (bottomChain n p) ++ [((2, 1), (1, 1))] ∧
    (cycleSqSum (fjordVertices n p q) : ℤ) =
      3 + (∑ c ∈ Finset.Ico 5 (2 * n - 2), (chainSqSum (diagChain n p q c) : ℤ)) +
        (chainSqSum (topRightChain n q) : ℤ) + (chainSqSum (rightChain n q) : ℤ) +
        (chainSqSum (bottomChain n p) : ℤ) + 1 := by
  obtain ⟨hloop_ne, hloop_last, _, hloop_ed, hloop_sum⟩ :=
    init_diagLoop_props_aux hn hp1 hpn hq1 hqn (2 * n - 7) (by omega)
  have htr := topRightChain_props hn hqn
  have hr := rightChain_props hn hq1 hqn
  have hb := bottomChain_props hn hp1 hpn
  have htr_ne : topRightChain n q ≠ [] := topRightChain_ne_nil n q
  have hr_ne : rightChain n q ≠ [] := rightChain_ne_nil n q
  have hb_ne : bottomChain n p ≠ [] := bottomChain_ne_nil n p
  have htr_t : (topRightChain n q).tail ≠ [] := by simp [topRightChain_def, fjordTopRight_def]
  have hr_t : (rightChain n q).tail ≠ [] := by simp [rightChain_def, fjordRight_def]
  have hb_t : (bottomChain n p).tail ≠ [] := by
    simp [bottomChain_def, fjordBottom_def, show n - p - 2 ≠ 0 by omega]
  let P1 := fjordInit ++ (List.range' 5 (2 * n - 7)).flatMap (fjordDiagStep n p q)
  have hgl1 : P1.getLast hloop_ne = (topRightChain n q).head htr_ne := by
    rw [hloop_last hloop_ne]
    have hs : fjordStartIdx n p q (2 * n - 2) = 0 := by
      rw [fjordStartIdx_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        show 2 * n - 2 - 1 = 2 * n - 3 by omega, fjordJ_last hn hpn]
    have hx : diagXLo n (2 * n - 2) = n - 2 := by rw [diagXLo_def]; omega
    rw [show 5 + (2 * n - 7) = 2 * n - 2 by omega, hs, hx]
    have htr_head : (topRightChain n q).head htr_ne = ((n : ℤ) - 2, (n : ℤ)) := by
      simp [topRightChain_def, fjordTopRight_def]
    rw [htr_head]; ext <;> push_cast <;> omega
  let P2 := P1 ++ (topRightChain n q).tail
  have hP2 : P2 ≠ [] := List.append_ne_nil_of_left_ne_nil hloop_ne _
  have hgl2 : P2.getLast hP2 = (rightChain n q).head hr_ne := by
    rw [List.getLast_append_of_ne_nil _ htr_t, List.getLast_tail htr_t, htr.2.2.1]
    simp [rightChain_def]
  let P3 := P2 ++ (rightChain n q).tail
  have hP3 : P3 ≠ [] := List.append_ne_nil_of_left_ne_nil hP2 _
  have hgl3 : P3.getLast hP3 = (bottomChain n p).head hb_ne := by
    rw [List.getLast_append_of_ne_nil _ hr_t, List.getLast_tail hr_t, hr.2.2.1]
    simp [bottomChain_def]
  let P4 := P3 ++ (bottomChain n p).tail
  have hP4 : P4 ≠ [] := List.append_ne_nil_of_left_ne_nil hP3 _
  have hgl4 : P4.getLast hP4 = (2, 1) := by
    rw [List.getLast_append_of_ne_nil _ hb_t, List.getLast_tail hb_t, hb.2.2.1]
  have hfv_eq : fjordVertices n p q = P4 := by
    rw [fjordVertices_eq_parts]
    simp [P4, P3, P2, P1, fjordInit_def, fjordDiagLoop_def, topRightChain_def, rightChain_def,
      bottomChain_def, List.append_assoc]
  obtain ⟨tl, htl⟩ : ∃ tl, fjordVertices n p q = (1, 1) :: tl := ⟨_, by rw [fjordVertices_def]; rfl⟩
  have hlast_tl : ((1, 1) :: tl).getLast (List.cons_ne_nil _ _) = (2, 1) :=
    (list_getLast_congr (htl.symm.trans hfv_eq) (List.cons_ne_nil _ _) hP4).trans hgl4
  refine ⟨?_, ?_⟩
  · rw [htl, cycleEdges_eq_chainEdges_append, hlast_tl, ← htl, hfv_eq]
    change chainEdges (P3 ++ (bottomChain n p).tail) ++ [((2, 1), (1, 1))] = _
    rw [chainEdges_append_tail hP3 hb_ne hgl3,
      chainEdges_append_tail hP2 hr_ne hgl2,
      chainEdges_append_tail hloop_ne htr_ne hgl1, hloop_ed]
  · rw [htl, cycleSqSum_cons, hlast_tl, ← htl, hfv_eq]
    change (chainSqSum (P3 ++ (bottomChain n p).tail) + edgeSqLen ((2, 1), (1, 1)) : ℤ) = _
    rw [chainSqSum_append_tail hP3 hb_ne hgl3,
      chainSqSum_append_tail hP2 hr_ne hgl2,
      chainSqSum_append_tail hloop_ne htr_ne hgl1]
    push_cast; rw [hloop_sum, show 5 + (2 * n - 7) = 2 * n - 2 by omega]
    simp [edgeSqLen_def]

private lemma fjordVertices_edges_valid {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    (∀ e ∈ cycleEdges (fjordVertices n p q), IsPrimitiveStep e.1 e.2) ∧
    (∀ e₁ ∈ cycleEdges (fjordVertices n p q), ∀ e₂ ∈ cycleEdges (fjordVertices n p q),
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  have hsplit := (fjordVertices_cycle_split hn hp1 hpn hq1 hqn).1
  have htr := topRightChain_props hn hqn
  have hr := rightChain_props hn hq1 hqn
  have hb := bottomChain_props hn hp1 hpn
  have hall_grid : ∀ e ∈ cycleEdges (fjordVertices n p q),
      e.1 ∈ gridFinset n ∧ e.2 ∈ gridFinset n := by
    have hlen := fjordVertices_length hn hp1 hpn hq1 hqn
    have hmem := mem_fjordVertices_gridFinset hn hp1 hpn hq1 hqn
    intro e he; obtain ⟨i, hi⟩ := (mem_cycleEdges_iff hlen (by nlinarith)).mp he
    rw [hi, listToCycle_def, listToCycle_def]
    exact ⟨hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _)⟩
  have hprim_init :
      ∀ e ∈ chainEdges fjordInit, IsPrimitiveStep e.1 e.2 ∧ e.1.1 = 1 ∧ e.2.1 = 1 := by
    intro e he
    simp only [fjordInit_def, chainEdges_cons_cons, chainEdges_singleton, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      exact ⟨isPrimitiveStep_of_abs_dy_eq_one (by norm_num), rfl, rfl⟩
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [hsplit] at he
    simp only [List.mem_append, List.mem_flatMap, List.mem_range', one_mul,
      List.mem_singleton] at he
    rcases he with ((((he | ⟨_, ⟨k, hk, rfl⟩, he⟩) | he) | he) | he) | rfl
    · exact (hprim_init e he).1
    · exact ((diagChain_props hn hp1 hpn hq1 hqn (by omega) (by omega)).2.2.2.1 e he).1
    · exact (htr.2.2.2.1 e he).1
    · exact (hr.2.2.2.1 e he).1
    · exact (hb.2.2.2.1 e he).1
    · exact isPrimitiveStep_of_abs_dx_eq_one (by norm_num)
  have hbdry : ∀ e₁ ∈ cycleEdges (fjordVertices n p q), ∀ e₂ ∈ cycleEdges (fjordVertices n p q),
      ((e₁.1.1 = 1 ∧ e₁.2.1 = 1) ∨ (e₁.1.1 = n ∧ e₁.2.1 = n) ∨
       (e₁.1.2 = 1 ∧ e₁.2.2 = 1) ∨ (e₁.1.2 = n ∧ e₁.2.2 = n)) →
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
    intro e₁ _ e₂ he₂ hbd
    have hg := hall_grid e₂ he₂
    have h1 := mem_gridFinset_iff.mp hg.1; have h2 := mem_gridFinset_iff.mp hg.2
    rcases hbd with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact not_latticeSegmentsCross_of_x_le (by omega)
    · exact not_latticeSegmentsCross_of_x_ge (by omega)
    · exact not_latticeSegmentsCross_of_y_le (by omega)
    · exact not_latticeSegmentsCross_of_y_ge (by omega)
  have hr_pt : ∀ pt ∈ rightChain n q,
      (n : ℤ) - 1 ≤ pt.1 ∧ (pt = ((n : ℤ), 1) ∨ (n : ℤ) + 2 ≤ pt.1 + pt.2) := fun pt hpt ↦ by
    rw [rightChain_def, List.singleton_append, List.mem_cons] at hpt
    rcases hpt with rfl | hpt
    · exact ⟨by omega, Or.inr (by dsimp; omega)⟩
    · rcases (hr.2.1 pt hpt).2 with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
      · rcases eq_or_ne pt.2 1 with h | h
        · exact ⟨by omega, Or.inl (Prod.ext hx h)⟩
        · exact ⟨by omega, Or.inr (by omega)⟩
  have hb_pt : ∀ pt ∈ bottomChain n p,
      pt.2 ≤ 2 ∧ pt.1 + pt.2 ≤ n + 1 ∧ (pt = ((n : ℤ), 1) ∨ pt.1 ≤ (n : ℤ) - 1) :=
    fun pt hpt ↦ by
    rw [bottomChain_def, List.singleton_append, List.mem_cons] at hpt
    rcases hpt with rfl | hpt
    · exact ⟨by omega, by dsimp; omega, Or.inl rfl⟩
    · rcases (hb.2.1 pt hpt).2 with ⟨hy, _, hx⟩ | ⟨hy, _, hx⟩ <;>
        exact ⟨by omega, by omega, Or.inr (by omega)⟩
  have hdiag_mem : ∀ c, 5 ≤ c → c ≤ 2 * n - 3 → ∀ e ∈ chainEdges (diagChain n p q c),
      e.1.1 ≤ n - 1 ∧ e.2.1 ≤ n - 1 ∧ 2 ≤ e.1.2 ∧ 2 ≤ e.2.2 ∧
      (c : ℤ) ≤ e.1.1 + e.1.2 ∧ e.1.1 + e.1.2 ≤ c + 1 ∧
      (c : ℤ) ≤ e.2.1 + e.2.2 ∧ e.2.1 + e.2.2 ≤ c + 1 := fun c hc5 hc3 e he ↦
    ((diagChain_props hn hp1 hpn hq1 hqn hc5 hc3).2.2.2.1 e he).2.2
  have hrb : ∀ e₁ ∈ chainEdges (rightChain n q), ∀ e₂ ∈ chainEdges (bottomChain n p),
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := fun e₁ he₁ e₂ he₂ ↦ by
    have m1 := chainEdges_mem he₁; have m2 := chainEdges_mem he₂
    have p1a := hr_pt _ m1.1; have p1b := hr_pt _ m1.2
    have p2a := hb_pt _ m2.1; have p2b := hb_pt _ m2.2
    rcases p2a.2.2 with ha | ha <;> rcases p2b.2.2 with hb' | hb'
    · rcases p1a.2 with h1a | h1a <;> rcases p1b.2 with h1b | h1b
      · exact not_latticeSegmentsCross_of_shared (Or.inl (h1a.trans ha.symm))
      · exact not_latticeSegmentsCross_of_shared (Or.inl (h1a.trans ha.symm))
      · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inr (Or.inl (h1b.trans ha.symm))))
      · exact not_latticeSegmentsCross_of_diag_ge (by omega)
    · rcases p1a.2 with h1a | h1a <;> rcases p1b.2 with h1b | h1b
      · exact not_latticeSegmentsCross_of_shared (Or.inl (h1a.trans ha.symm))
      · exact not_latticeSegmentsCross_of_shared (Or.inl (h1a.trans ha.symm))
      · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inr (Or.inl (h1b.trans ha.symm))))
      · exact not_latticeSegmentsCross_of_diag_ge (by omega)
    · rcases p1a.2 with h1a | h1a <;> rcases p1b.2 with h1b | h1b
      · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inl (h1a.trans hb'.symm)))
      · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inl (h1a.trans hb'.symm)))
      · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inr (Or.inr (h1b.trans hb'.symm))))
      · exact not_latticeSegmentsCross_of_diag_ge (by omega)
    · exact not_latticeSegmentsCross_of_x_ge (by omega)
  have hnb : ∀ e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ),
      ((∃ k, k < 2 * n - 7 ∧ e₁ ∈ chainEdges (diagChain n p q (5 + k))) ∨
        e₁ ∈ chainEdges (rightChain n q) ∨ e₁ ∈ chainEdges (bottomChain n p)) →
      ((∃ k, k < 2 * n - 7 ∧ e₂ ∈ chainEdges (diagChain n p q (5 + k))) ∨
        e₂ ∈ chainEdges (rightChain n q) ∨ e₂ ∈ chainEdges (bottomChain n p)) →
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
    have hcore : ∀ e₁ e₂,
        ((∃ k, k < 2 * n - 7 ∧ e₁ ∈ chainEdges (diagChain n p q (5 + k))) ∨
          e₁ ∈ chainEdges (rightChain n q) ∨ e₁ ∈ chainEdges (bottomChain n p)) →
        ((∃ k, k < 2 * n - 7 ∧ e₂ ∈ chainEdges (diagChain n p q (5 + k))) ∨
          e₂ ∈ chainEdges (rightChain n q) ∨ e₂ ∈ chainEdges (bottomChain n p)) →
        (∀ c₁ c₂, 5 ≤ c₁ → c₁ ≤ 2 * n - 3 → 5 ≤ c₂ → c₂ ≤ 2 * n - 3 →
          e₁ ∈ chainEdges (diagChain n p q c₁) → e₂ ∈ chainEdges (diagChain n p q c₂) →
          ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) →
        ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
      intro e₁ e₂ h1 h2 hdd
      rcases h1 with ⟨k₁, hk₁, he₁⟩ | he₁ | he₁ <;> rcases h2 with ⟨k₂, hk₂, he₂⟩ | he₂ | he₂
      · exact hdd (5 + k₁) (5 + k₂) (by omega) (by omega) (by omega) (by omega) he₁ he₂
      · have d1 := hdiag_mem (5 + k₁) (by omega) (by omega) e₁ he₁
        have r2a := hr_pt _ (chainEdges_mem he₂).1; have r2b := hr_pt _ (chainEdges_mem he₂).2
        exact not_latticeSegmentsCross_of_x_le (by omega)
      · have d1 := hdiag_mem (5 + k₁) (by omega) (by omega) e₁ he₁
        have b2a := hb_pt _ (chainEdges_mem he₂).1; have b2b := hb_pt _ (chainEdges_mem he₂).2
        exact not_latticeSegmentsCross_of_y_ge (by omega)
      · have d2 := hdiag_mem (5 + k₂) (by omega) (by omega) e₂ he₂
        have r1a := hr_pt _ (chainEdges_mem he₁).1; have r1b := hr_pt _ (chainEdges_mem he₁).2
        exact fun h ↦ not_latticeSegmentsCross_of_x_le (by omega) (not_latticeSegmentsCross_symm h)
      · exact chainEdges_noncrossing_of_linear_mono _ _ (Or.inr (by decide)) _
          (fun e he ↦ (hr.2.2.2.1 e he).2) e₁ he₁ e₂ he₂
      · exact hrb e₁ he₁ e₂ he₂
      · have d2 := hdiag_mem (5 + k₂) (by omega) (by omega) e₂ he₂
        have b1a := hb_pt _ (chainEdges_mem he₁).1; have b1b := hb_pt _ (chainEdges_mem he₁).2
        exact fun h ↦ not_latticeSegmentsCross_of_y_ge (by omega) (not_latticeSegmentsCross_symm h)
      · exact fun h ↦ hrb e₂ he₂ e₁ he₁ (not_latticeSegmentsCross_symm h)
      · exact chainEdges_noncrossing_of_linear_mono _ _ (Or.inl (by decide)) _
          (fun e he ↦ (hb.2.2.2.1 e he).2) e₁ he₁ e₂ he₂
    intro e₁ e₂ h1 h2
    refine hcore e₁ e₂ h1 h2 fun c₁ c₂ hc1a hc1b hc2a hc2b he₁ he₂ ↦ ?_
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · have d1 := hdiag_mem c₁ hc1a hc1b e₁ he₁; have d2 := hdiag_mem c₂ hc2a hc2b e₂ he₂
      exact not_latticeSegmentsCross_of_diag_le (by omega)
    · have hA : ((fjordKEff n p q c₁ : ℤ) - fjordJ n p q c₁ - 1) + 1 ≠ 0 := by
        have := fjordJ_bounds (p := p) (q := q) hn hc1a hc1b; omega
      exact chainEdges_noncrossing_of_linear_mono _ _ (Or.inl hA) _
        (fun e he ↦ ((diagChain_props hn hp1 hpn hq1 hqn hc1a hc1b).2.2.2.1 e he).2.1)
        e₁ he₁ e₂ he₂
    · have d1 := hdiag_mem c₁ hc1a hc1b e₁ he₁; have d2 := hdiag_mem c₂ hc2a hc2b e₂ he₂
      exact not_latticeSegmentsCross_of_diag_ge (by omega)
  have hclas : ∀ e ∈ cycleEdges (fjordVertices n p q),
      ((e.1.1 = 1 ∧ e.2.1 = 1) ∨ (e.1.1 = n ∧ e.2.1 = n) ∨
       (e.1.2 = 1 ∧ e.2.2 = 1) ∨ (e.1.2 = n ∧ e.2.2 = n)) ∨
      ((∃ k, k < 2 * n - 7 ∧ e ∈ chainEdges (diagChain n p q (5 + k))) ∨
        e ∈ chainEdges (rightChain n q) ∨ e ∈ chainEdges (bottomChain n p)) := by
    intro e he; rw [hsplit] at he
    simp only [List.mem_append, List.mem_flatMap, List.mem_range', one_mul,
      List.mem_singleton] at he
    rcases he with ((((he | ⟨_, ⟨k, hk, rfl⟩, he⟩) | he) | he) | he) | rfl
    · exact Or.inl (Or.inl ⟨(hprim_init e he).2.1, (hprim_init e he).2.2⟩)
    · exact Or.inr (Or.inl ⟨k, hk, he⟩)
    · rcases (htr.2.2.2.1 e he).2 with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  intro e₁ he₁ e₂ he₂ _
  rcases hclas e₁ he₁ with b1 | nb1 <;> rcases hclas e₂ he₂ with b2 | nb2
  · exact hbdry e₁ he₁ e₂ he₂ b1
  · exact hbdry e₁ he₁ e₂ he₂ b1
  · exact fun h ↦ hbdry e₂ he₂ e₁ he₁ b2 (not_latticeSegmentsCross_symm h)
  · exact hnb e₁ e₂ nb1 nb2

/-- The general two-fjord polygon `fjordPolygon n p q hlen` is a valid `IsGridPolygon n`. -/
lemma isGridPolygon_fjordPolygon {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) (hlen : (fjordVertices n p q).length = n * n) :
    IsGridPolygon n (fjordPolygon n p q hlen) := by
  have hv := fjordVertices_edges_valid hn hp1 hpn hq1 hqn
  rw [fjordPolygon_def]
  exact isGridPolygon_listToCycle (by nlinarith) (fjordVertices n p q) hlen
    (fjordVertices_nodup hn hp1 hpn hq1 hqn)
    (mem_fjordVertices_gridFinset hn hp1 hpn hq1 hqn) hv.1 hv.2

/-! ### Exact squared edge-length sum and lower bound on `seqA n` -/

private lemma two_mul_sum_Ico_gainU {n : ℕ} (hn : 5 ≤ n) :
    2 * ∑ k ∈ Finset.Ico 2 n, gainU k = seqBeta n - 6 * (n : ℤ) ^ 2 + 26 * n - 28 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Finset.Ico 2 5 = {2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hU2 : gainU 2 = 1 := by rw [gainU_def]; norm_num
    have hU3 : gainU 3 = 5 := by rw [gainU_def]; norm_num
    have hU4 : gainU 4 = 19 := by rw [gainU_def]; norm_num
    rw [hU2, hU3, hU4, seqBeta_five]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih,
      seqBeta_rec (show 1 ≤ m + 1 by omega), Nat.add_sub_cancel]; push_cast; ring

private lemma sum_Ico_gainU_fjordKEff {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    ∑ c ∈ Finset.Ico 5 (2 * n - 2), gainU (fjordKEff n p q c) =
      2 * (∑ k ∈ Finset.Ico 2 n, gainU k) - 1 - gainU (p + 2) - gainU (q + 1) := by
  have hU2 : gainU 2 = 1 := by rw [gainU_def]; norm_num
  have hlo : ∑ c ∈ Finset.Ico 5 (n + 1), gainU (fjordKEff n p q c) =
      (∑ k ∈ Finset.Ico 2 n, gainU k) - 1 - gainU (p + 2) := by
    rcases eq_or_ne p 1 with rfl | hp2
    · have hcongr : ∑ c ∈ Finset.Ico 5 (n + 1), gainU (fjordKEff n 1 q c) =
          ∑ c ∈ Finset.Ico 5 (n + 1), gainU (c - 1) :=
        Finset.sum_congr rfl fun c hc ↦ by
          rw [Finset.mem_Ico] at hc; rw [fjordKEff_def]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (by omega)]
      have h24 : ∑ k ∈ Finset.Ico 2 n, gainU k =
          gainU 2 + (gainU 3 + ∑ k ∈ Finset.Ico 4 n, gainU k) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hcongr, sum_Ico_sub_shift gainU 5 (n + 1) 1 (by omega) (by omega),
        show 5 - 1 = 4 by rfl, show n + 1 - 1 = n by omega, h24, hU2]; ring
    · have hp_ge2 : 2 ≤ p := by omega
      have hs1 : Finset.Ico 5 (n + 1) =
          Finset.Ico 5 (p + 3) ∪ Finset.Ico (p + 3) (p + 4) ∪ Finset.Ico (p + 4) (n + 1) := by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
          Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      have hd1 := Finset.Ico_disjoint_Ico_consecutive 5 (p + 3) (p + 4)
      have hd2 : Disjoint (Finset.Ico 5 (p + 3) ∪ Finset.Ico (p + 3) (p + 4))
          (Finset.Ico (p + 4) (n + 1)) := by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
        exact Finset.Ico_disjoint_Ico_consecutive _ _ _
      have hp1' : ∑ c ∈ Finset.Ico 5 (p + 3), gainU (fjordKEff n p q c) =
          ∑ k ∈ Finset.Ico 3 (p + 1), gainU k := by
        have hc : ∑ c ∈ Finset.Ico 5 (p + 3), gainU (fjordKEff n p q c) =
            ∑ c ∈ Finset.Ico 5 (p + 3), gainU (c - 2) :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [Finset.mem_Ico] at hc; rw [fjordKEff_def, ite_eq_left_iff.mpr (by omega)]
        rw [hc]; simpa [show p + 3 - 2 = p + 1 by omega] using
          sum_Ico_sub_shift gainU 5 (p + 3) 2 (by omega) (by omega)
      have hp2' : ∑ c ∈ Finset.Ico (p + 3) (p + 4), gainU (fjordKEff n p q c) = gainU (p + 1) := by
        rw [show Finset.Ico (p + 3) (p + 4) = {p + 3} by ext x; simp, Finset.sum_singleton]
        rw [fjordKEff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (by omega)]
      have hp3' : ∑ c ∈ Finset.Ico (p + 4) (n + 1), gainU (fjordKEff n p q c) =
          ∑ k ∈ Finset.Ico (p + 3) n, gainU k := by
        have hc : ∑ c ∈ Finset.Ico (p + 4) (n + 1), gainU (fjordKEff n p q c) =
            ∑ c ∈ Finset.Ico (p + 4) (n + 1), gainU (c - 1) :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [Finset.mem_Ico] at hc; rw [fjordKEff_def]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
              ite_eq_left_iff.mpr (by omega)]
        rw [hc]; simpa [show p + 4 - 1 = p + 3 by omega, show n + 1 - 1 = n by omega] using
          sum_Ico_sub_shift gainU (p + 4) (n + 1) 1 (by omega) (by omega)
      have h2n : ∑ k ∈ Finset.Ico 2 n, gainU k =
          gainU 2 + (∑ k ∈ Finset.Ico 3 (p + 1), gainU k + gainU (p + 1) + gainU (p + 2) +
            ∑ k ∈ Finset.Ico (p + 3) n, gainU k) := by
        have hc : ∑ k ∈ Finset.Ico 3 n, gainU k =
            ∑ k ∈ Finset.Ico 3 (p + 3), gainU k + ∑ k ∈ Finset.Ico (p + 3) n, gainU k := by
          rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
            Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), hc,
          show p + 3 = (p + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
          show p + 2 = (p + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [hs1, Finset.sum_union hd2, Finset.sum_union hd1, hp1', hp2', hp3', h2n, hU2]; ring
  have hhi : ∑ c ∈ Finset.Ico (n + 1) (2 * n - 2), gainU (fjordKEff n p q c) =
      (∑ k ∈ Finset.Ico 2 n, gainU k) - gainU (q + 1) := by
    have hp1' : ∑ c ∈ Finset.Ico (n + 1) (2 * n - q - 1), gainU (fjordKEff n p q c) =
        ∑ k ∈ Finset.Ico (q + 2) n, gainU k := by
      have hc : ∑ c ∈ Finset.Ico (n + 1) (2 * n - q - 1), gainU (fjordKEff n p q c) =
          ∑ c ∈ Finset.Ico (n + 1) (2 * n - q - 1), gainU (2 * n - c) :=
        Finset.sum_congr rfl fun c hc ↦ by
          rw [Finset.mem_Ico] at hc; rw [fjordKEff_def]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (by omega)]
      rw [hc]; simpa [show 2 * n + 1 - (2 * n - q - 1) = q + 2 by omega,
        show 2 * n + 1 - (n + 1) = n by omega] using
        sum_Ico_rev_shift gainU (n + 1) (2 * n - q - 1) (2 * n) (by omega) (by omega)
    have hp2' : ∑ c ∈ Finset.Ico (2 * n - q - 1) (2 * n - 2), gainU (fjordKEff n p q c) =
        ∑ k ∈ Finset.Ico 2 (q + 1), gainU k := by
      have hc : ∑ c ∈ Finset.Ico (2 * n - q - 1) (2 * n - 2), gainU (fjordKEff n p q c) =
          ∑ c ∈ Finset.Ico (2 * n - q - 1) (2 * n - 2), gainU (2 * n - 1 - c) :=
        Finset.sum_congr rfl fun c hc ↦ by
          rw [Finset.mem_Ico] at hc; rw [fjordKEff_def]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      rw [hc]; simpa [show 2 * n - 1 + 1 - (2 * n - 2) = 2 by omega,
        show 2 * n - 1 + 1 - (2 * n - q - 1) = q + 1 by omega] using
        sum_Ico_rev_shift gainU (2 * n - q - 1) (2 * n - 2) (2 * n - 1) (by omega) (by omega)
    have h2n : ∑ k ∈ Finset.Ico 2 n, gainU k =
        ∑ k ∈ Finset.Ico 2 (q + 1), gainU k + gainU (q + 1) +
          ∑ k ∈ Finset.Ico (q + 2) n, gainU k := by
      have hb : ∑ k ∈ Finset.Ico 2 n, gainU k =
          ∑ k ∈ Finset.Ico 2 (q + 2), gainU k + ∑ k ∈ Finset.Ico (q + 2) n, gainU k := by
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
          Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      rw [hb, show q + 2 = (q + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : n + 1 ≤ 2 * n - q - 1) (by omega),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hp1', hp2', h2n]; ring
  rw [← Finset.Ico_union_Ico_eq_Ico (by omega : 5 ≤ n + 1) (by omega : n + 1 ≤ 2 * n - 2),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hlo, hhi]; ring

/-- The exact squared edge-length sum of `fjordVertices n p q` equals `fjordFormula n p q`. -/
lemma cycleSqSum_fjordVertices {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    (cycleSqSum (fjordVertices n p q) : ℤ) = fjordFormula n p q := by
  have hsplit := (fjordVertices_cycle_split hn hp1 hpn hq1 hqn).2
  have htr := (topRightChain_props hn hqn).2.2.2.2
  have hr := (rightChain_props hn hq1 hqn).2.2.2.2
  have hb := (bottomChain_props hn hp1 hpn).2.2.2.2
  have hdiag_sum :
      ∑ c ∈ Finset.Ico 5 (2 * n - 2), (chainSqSum (diagChain n p q c) : ℤ) =
        (∑ c ∈ Finset.Ico 5 (2 * n - 2), gainU (fjordKEff n p q c)) +
          (∑ c ∈ Finset.Ico 5 (2 * n - 2), 2 * (((diagPts n p q c).length : ℤ) - 1)) +
          ∑ c ∈ Finset.Ico 5 (2 * n - 2),
            (2 * ((fjordJ n p q c : ℤ) - 1) - 2 * fjordStartIdx n p q c) := by
    have heq : ∑ c ∈ Finset.Ico 5 (2 * n - 2), (chainSqSum (diagChain n p q c) : ℤ) =
        ∑ c ∈ Finset.Ico 5 (2 * n - 2),
          (gainU (fjordKEff n p q c) + 2 * (((diagPts n p q c).length : ℤ) - 1) +
            (2 * ((fjordJ n p q c : ℤ) - 1) - 2 * fjordStartIdx n p q c)) :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [Finset.mem_Ico] at hc
        linarith [(diagChain_props hn hp1 hpn hq1 hqn hc.1 (by omega)).2.2.2.2]
    rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have htele : ∀ m : ℕ, 6 ≤ m → m ≤ 2 * n - 2 →
      ∑ c ∈ Finset.Ico 5 m, (2 * ((fjordJ n p q c : ℤ) - 1) - 2 * fjordStartIdx n p q c) =
        2 * ((fjordJ n p q (m - 1) : ℤ) - 1) := by
    intro m hm6 hmm
    induction m, hm6 using Nat.le_induction with
    | base =>
      rw [show Finset.Ico 5 6 = {5} by ext x; simp, Finset.sum_singleton]
      simp [fjordStartIdx_def]
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      have hs : (fjordStartIdx n p q m : ℤ) = (fjordJ n p q (m - 1) : ℤ) - 1 := by
        rw [fjordStartIdx_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        zify [(fjordJ_bounds (p := p) (q := q) hn (c := m - 1) (by omega) (by omega)).1]
      rw [hs, Nat.add_sub_cancel]; ring
  have htele_top : ∑ c ∈ Finset.Ico 5 (2 * n - 2),
      (2 * ((fjordJ n p q c : ℤ) - 1) - 2 * fjordStartIdx n p q c) = 0 := by
    rw [htele (2 * n - 2) (by omega) le_rfl, show 2 * n - 2 - 1 = 2 * n - 3 by omega,
      fjordJ_last hn hpn]; norm_num
  have hlen_last : (diagPts n p q (2 * n - 2)).length = 1 := by
    rw [diagPts_length hn hp1 hpn hq1 hqn (by omega) le_rfl]
    rw [diagXLo_def, diagXHi_def]; split_ifs <;> omega
  have hlen_sum : ∑ c ∈ Finset.Ico 5 (2 * n - 2), 2 * (((diagPts n p q c).length : ℤ) - 1) =
      2 * (n : ℤ) ^ 2 - 8 * n + 8 - 2 * p - 2 * q := by
    have h1 := sum_Ico_diagPts_length hn hp1 hpn hq1 hqn
    have h2 : ∑ c ∈ Finset.Ico 5 (2 * n - 1), ((diagPts n p q c).length : ℤ) =
        (∑ c ∈ Finset.Ico 5 (2 * n - 2), ((diagPts n p q c).length : ℤ)) +
          ((diagPts n p q (2 * n - 2)).length : ℤ) := by
      rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [hlen_last] at h2
    have h3 : ∑ c ∈ Finset.Ico 5 (2 * n - 2), 2 * (((diagPts n p q c).length : ℤ) - 1) =
        2 * (∑ c ∈ Finset.Ico 5 (2 * n - 2), ((diagPts n p q c).length : ℤ)) -
          2 * ((2 * n - 2 : ℕ) - 5 : ℤ) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, mul_one]; omega
    rw [h3]; omega
  rw [hsplit, htr, hr, hb, hdiag_sum, htele_top, hlen_sum,
    sum_Ico_gainU_fjordKEff hn hp1 hpn hq1 hqn, two_mul_sum_Ico_gainU hn, fjordFormula_def]; ring

/-- The fjord sum `fjordFormula n p q` bounds `seqA n` from below for `5 ≤ n` and
`1 ≤ p, q ≤ n - 3`. -/
lemma fjordFormula_le_seqA {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) : fjordFormula n p q ≤ (seqA n : ℤ) := by
  have hle : cycleSqSum (fjordVertices n p q) ≤ seqA n :=
    cycleSqSum_le_seqA (by nlinarith) (fjordVertices n p q)
      (fjordVertices_length hn hp1 hpn hq1 hqn) (fjordVertices_nodup hn hp1 hpn hq1 hqn)
      (mem_fjordVertices_gridFinset hn hp1 hpn hq1 hqn)
      (fjordVertices_edges_valid hn hp1 hpn hq1 hqn).1
      (fjordVertices_edges_valid hn hp1 hpn hq1 hqn).2
  rw [← cycleSqSum_fjordVertices hn hp1 hpn hq1 hqn]
  exact_mod_cast hle

/-- Real-valued lower bound `(fjordFormula n p q : ℝ) ≤ (seqA n : ℝ)`. -/
lemma fjordFormula_le_seqA_real {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) : (fjordFormula n p q : ℝ) ≤ (seqA n : ℝ) := by
  exact_mod_cast fjordFormula_le_seqA hn hp1 hpn hq1 hqn

end Papers.arxiv_2311_03011
