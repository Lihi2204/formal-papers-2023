module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.TriangleHide

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Liberating a Separating Line (Lemma 4.2, `lem:libLine`)

This module formalizes **Lemma 4.2 (`lem:libLine`)**: given a matching `S` of `n` segments on a
convex point set `C`, and a separating segment `s(p, q)` (`p, q ∉ convexHull ℝ C`,
`openSegment ℝ p q` meeting `convexHull ℝ C`), there exists a removal-and-insertion-choice flip
sequence of length at most `S.card` on `s(p, q) ::ₘ S` reaching a multigraph with zero segments
crossing `lineThrough p q`.
-/

public section

namespace Papers.arxiv_2307_00853

/-- Parity-alternating suffix loop for Lemma 4.2 (`lem:libLine`): clears a list `L` of ordered
non-crossing segments straddling `lineThrough p q` in `L.length` RI flips. -/
private theorem libLine_loop_tail {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hgenC : EuclideanSpace.InAffineGeneralPosition (C : Set Point))
    {p q : Point} (hpq : p ≠ q)
    (anchor : Point) (ha_an : anchor ∈ C) (hsgn_an : ℝ)
    (h_an_side : 0 < hsgn_an * orient p q anchor)
    (L : List (Point × Point)) :
    ∀ (w : Point), w ∈ C →
      (∀ e ∈ L, e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2 ∧
        0 < hsgn_an * orient p q e.1 ∧ hsgn_an * orient p q e.2 < 0) →
      (∀ e ∈ L, LineCrossSeg (lineThrough e.1 e.2) s(w, anchor)) →
      (∀ i j : ℕ, (hi : i < L.length) → (hj : j < L.length) → i < j →
        LineCrossSeg (lineThrough (L[j]'hj).1 (L[j]'hj).2) s((L[i]'hi).1, anchor) ∧
        LineCrossSeg (lineThrough (L[j]'hj).1 (L[j]'hj).2) s((L[i]'hi).2, anchor)) →
      (Even L.length → 0 < hsgn_an * orient p q w) →
      (Odd L.length → hsgn_an * orient p q w < 0) →
      ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0)
        (s(w, anchor) ::ₘ (L.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point))) L.length := by
  induction L with
  | nil =>
    intro w _ _ _ _ heven _
    have hw_pos : 0 < hsgn_an * orient p q w := heven ⟨0, rfl⟩
    refine ReachableRI.done ?_
    rw [linePotential_eq_zero_iff]; intro r hr
    rw [List.map_nil, Multiset.coe_nil] at hr
    rw [Multiset.mem_singleton.mp hr, lineCrossSeg_lineThrough_iff hpq]
    have hsq : hsgn_an * hsgn_an * (orient p q w * orient p q anchor) =
        (hsgn_an * orient p q w) * (hsgn_an * orient p q anchor) := by ring
    have hpos : 0 < (hsgn_an * orient p q w) * (hsgn_an * orient p q anchor) :=
      mul_pos hw_pos h_an_side
    nlinarith [sq_nonneg hsgn_an]
  | cons e L' ihL =>
    intro w hwC hLmem hLcr hLorder heven hodd
    have ⟨he1C, he2C, he12, he1_pos, he2_neg⟩ := hLmem e (by simp)
    have hcr_w : SegCross s(w, anchor) s(e.1, e.2) :=
      ((lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hgenC
        he1C he2C hwC ha_an he12).mp (hLcr e (by simp))).symm
    have hL'mem : ∀ e' ∈ L', e'.1 ∈ C ∧ e'.2 ∈ C ∧ e'.1 ≠ e'.2 ∧
        0 < hsgn_an * orient p q e'.1 ∧ hsgn_an * orient p q e'.2 < 0 :=
      fun e' he' ↦ hLmem e' (List.mem_cons_of_mem e he')
    have hL'order : ∀ i j : ℕ, (hi : i < L'.length) → (hj : j < L'.length) → i < j →
        LineCrossSeg (lineThrough (L'[j]'hj).1 (L'[j]'hj).2) s((L'[i]'hi).1, anchor) ∧
        LineCrossSeg (lineThrough (L'[j]'hj).1 (L'[j]'hj).2) s((L'[i]'hi).2, anchor) :=
      fun i j hi hj hij ↦
        hLorder (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    have hStep_eq : s(w, anchor) ::ₘ
        ((e :: L').map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point)) =
        s(w, anchor) ::ₘ s(e.1, e.2) ::ₘ
          (L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point)) := by simp
    rw [List.length_cons]
    rcases Nat.even_or_odd L'.length with hL'even | hL'odd
    · have hw_neg : hsgn_an * orient p q w < 0 :=
        hodd (by rw [List.length_cons, Nat.odd_add_one]; exact Nat.not_odd_iff_even.mpr hL'even)
      have hflip : IsFlipOutcome s(w, anchor) s(e.1, e.2) s(w, e.2) s(e.1, anchor) := by
        rw [isFlipOutcome_iff]
        refine ⟨hcr_w, w, anchor, e.1, e.2, rfl, rfl, Or.inr ?_⟩
        rw [Sym2.eq_swap (a := anchor) (b := e.1)]
      refine ReachableRI.step (flipStep_iff.mpr
        ⟨(L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point)), s(w, anchor), s(e.1, e.2),
          s(w, e.2), s(e.1, anchor), hStep_eq, rfl, hflip⟩) ?_
      have hL'cr : ∀ e' ∈ L', LineCrossSeg (lineThrough e'.1 e'.2) s(e.1, anchor) := by
        intro e' he'; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
        exact (hLorder 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.succ_pos j)).1
      have hsub := (ihL e.1 he1C hL'mem hL'cr hL'order (fun _ ↦ he1_pos)
        (fun h ↦ absurd hL'even (Nat.not_even_iff_odd.mpr h))).add_right (U := {s(w, e.2)})
      have hrew : (s(e.1, anchor) ::ₘ (L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point))) +
          {s(w, e.2)} = s(w, e.2) ::ₘ s(e.1, anchor) ::ₘ
            (L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point)) := by
        rw [add_comm, Multiset.singleton_add]
      rw [hrew] at hsub
      refine hsub.mono_pred (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, hlp₀⟩
      rw [linePotential_eq_zero_iff] at hlp₀ ⊢
      intro r hr
      rcases Multiset.mem_add.mp hr with hr0 | hr1
      · exact hlp₀ r hr0
      · rw [Multiset.mem_singleton.mp hr1, lineCrossSeg_lineThrough_iff hpq]
        have hpos : 0 < (hsgn_an * orient p q w) * (hsgn_an * orient p q e.2) :=
          mul_pos_of_neg_of_neg hw_neg he2_neg
        have hsq : hsgn_an * hsgn_an * (orient p q w * orient p q e.2) =
            (hsgn_an * orient p q w) * (hsgn_an * orient p q e.2) := by ring
        nlinarith [sq_nonneg hsgn_an]
    · have hw_pos : 0 < hsgn_an * orient p q w :=
        heven (by rw [List.length_cons, Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr hL'odd)
      have hflip : IsFlipOutcome s(w, anchor) s(e.1, e.2) s(w, e.1) s(e.2, anchor) := by
        rw [isFlipOutcome_iff]
        refine ⟨hcr_w, w, anchor, e.1, e.2, rfl, rfl, Or.inl ?_⟩
        rw [Sym2.eq_swap (a := anchor) (b := e.2)]
      refine ReachableRI.step (flipStep_iff.mpr
        ⟨(L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point)), s(w, anchor), s(e.1, e.2),
          s(w, e.1), s(e.2, anchor), hStep_eq, rfl, hflip⟩) ?_
      have hL'cr : ∀ e' ∈ L', LineCrossSeg (lineThrough e'.1 e'.2) s(e.2, anchor) := by
        intro e' he'; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
        exact (hLorder 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.succ_pos j)).2
      have hsub := (ihL e.2 he2C hL'mem hL'cr hL'order
        (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hL'odd))
        (fun _ ↦ he2_neg)).add_right (U := {s(w, e.1)})
      have hrew : (s(e.2, anchor) ::ₘ (L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point))) +
          {s(w, e.1)} = s(w, e.1) ::ₘ s(e.2, anchor) ::ₘ
            (L'.map (fun x ↦ s(x.1, x.2)) : Multiset (Sym2 Point)) := by
        rw [add_comm, Multiset.singleton_add]
      rw [hrew] at hsub
      refine hsub.mono_pred (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, hlp₀⟩
      rw [linePotential_eq_zero_iff] at hlp₀ ⊢
      intro r hr
      rcases Multiset.mem_add.mp hr with hr0 | hr1
      · exact hlp₀ r hr0
      · rw [Multiset.mem_singleton.mp hr1, lineCrossSeg_lineThrough_iff hpq]
        have hpos : 0 < (hsgn_an * orient p q w) * (hsgn_an * orient p q e.1) :=
          mul_pos hw_pos he1_pos
        have hsq : hsgn_an * hsgn_an * (orient p q w * orient p q e.1) =
            (hsgn_an * orient p q w) * (hsgn_an * orient p q e.1) := by ring
        nlinarith [sq_nonneg hsgn_an]

/-- First two flips plus parity-alternating suffix loop for Lemma 4.2 (`lem:libLine`). -/
private theorem libLine_run_from_cross {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hgenC : EuclideanSpace.InAffineGeneralPosition (C : Set Point))
    {p q : Point} (hpq : p ≠ q)
    {A : Multiset (Sym2 Point)} {k : ℕ} (hk2 : 2 ≤ k)
    (hcrA : ∀ s ∈ A, SegCross s(p, q) s)
    (p' q' an b_an : Point) (hsgn_an : ℝ)
    (hpq_eq : s(p', q') = s(p, q)) (hanC : an ∈ C)
    (han_side : 0 < hsgn_an * orient p q an)
    (L_all : List (Point × Point)) (hLlen : L_all.length = k - 1)
    (hA_split : A = s(an, b_an) ::ₘ (L_all.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)))
    (hLmem : ∀ e ∈ L_all, e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2 ∧
      0 < hsgn_an * orient p q e.1 ∧ hsgn_an * orient p q e.2 < 0)
    (hLorder : ∀ i j : ℕ, (hi : i < L_all.length) → (hj : j < L_all.length) → i < j →
      LineCrossSeg (lineThrough (L_all[j]'hj).1 (L_all[j]'hj).2) s((L_all[i]'hi).1, an) ∧
      LineCrossSeg (lineThrough (L_all[j]'hj).1 (L_all[j]'hj).2) s((L_all[i]'hi).2, an))
    (hcr_f2 : SegCross s(p', an) s((L_all[0]'(by omega)).1, (L_all[0]'(by omega)).2)) :
    ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0) (s(p, q) ::ₘ A) k := by
  have hcr_an : SegCross s(p', q') s(an, b_an) := by
    rw [hpq_eq]; exact hcrA s(an, b_an) (by rw [hA_split]; simp)
  have hflip1 : IsFlipOutcome s(p', q') s(an, b_an) s(p', an) s(q', b_an) :=
    (isFlipOutcome_iff ..).mpr ⟨hcr_an, p', q', an, b_an, rfl, rfl, Or.inl rfl⟩
  have hno_q'ban : ¬ LineCrossSeg (lineThrough p q) s(q', b_an) := by
    rcases Sym2.eq_iff.mp hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lineCrossSeg_lineThrough_iff hpq, orient_self_right, zero_mul]; exact lt_irrefl 0
    · rw [lineCrossSeg_lineThrough_iff hpq, orient_self_left, zero_mul]; exact lt_irrefl 0
  cases L_all with
  | nil => simp at hLlen; omega
  | cons f L_rest =>
    have hLrest_len : L_rest.length = k - 2 := by simp at hLlen; omega
    have hk_eq : k = (L_rest.length + 1) + 1 := by omega
    rw [hk_eq, ← hpq_eq]
    have hStep1 : s(p', q') ::ₘ A =
        s(p', q') ::ₘ s(an, b_an) ::ₘ
          (s(f.1, f.2) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point))) := by
      rw [hA_split]; simp
    refine ReachableRI.step (flipStep_iff.mpr
      ⟨s(f.1, f.2) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)),
        s(p', q'), s(an, b_an), s(p', an), s(q', b_an), hStep1, rfl, hflip1⟩) ?_
    have ⟨hf1C, hf2C, _, hf1_pos, hf2_neg⟩ := hLmem f (by simp)
    have hLrest_mem : ∀ e ∈ L_rest, e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2 ∧
        0 < hsgn_an * orient p q e.1 ∧ hsgn_an * orient p q e.2 < 0 :=
      fun e he ↦ hLmem e (List.mem_cons_of_mem f he)
    have hLrest_ord : ∀ i j : ℕ, (hi : i < L_rest.length) → (hj : j < L_rest.length) → i < j →
        LineCrossSeg (lineThrough (L_rest[j]'hj).1 (L_rest[j]'hj).2) s((L_rest[i]'hi).1, an) ∧
        LineCrossSeg (lineThrough (L_rest[j]'hj).1 (L_rest[j]'hj).2) s((L_rest[i]'hi).2, an) :=
      fun i j hi hj hij ↦
        hLorder (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
    have hno_p'x : ∀ x : Point, ¬ LineCrossSeg (lineThrough p q) s(p', x) := fun x ↦ by
      rcases Sym2.eq_iff.mp hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [lineCrossSeg_lineThrough_iff hpq, orient_self_left, zero_mul]; exact lt_irrefl 0
      · rw [lineCrossSeg_lineThrough_iff hpq, orient_self_right, zero_mul]; exact lt_irrefl 0
    have hStep2 : s(p', an) ::ₘ s(q', b_an) ::ₘ
        (s(f.1, f.2) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point))) =
        s(p', an) ::ₘ s(f.1, f.2) ::ₘ
          (s(q', b_an) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point))) := by
      rw [Multiset.cons_swap s(q', b_an) s(f.1, f.2)]
    rcases Nat.even_or_odd L_rest.length with hEv | hOdd
    · have hflip2 : IsFlipOutcome s(p', an) s(f.1, f.2) s(p', f.2) s(f.1, an) := by
        rw [isFlipOutcome_iff]
        refine ⟨hcr_f2, p', an, f.1, f.2, rfl, rfl, Or.inr ?_⟩
        rw [Sym2.eq_swap (a := an) (b := f.1)]
      refine ReachableRI.step (flipStep_iff.mpr
        ⟨s(q', b_an) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)),
          s(p', an), s(f.1, f.2), s(p', f.2), s(f.1, an), hStep2, rfl, hflip2⟩) ?_
      have hcr_rest : ∀ e ∈ L_rest, LineCrossSeg (lineThrough e.1 e.2) s(f.1, an) := by
        intro e he; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        exact (hLorder 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.succ_pos j)).1
      have htail := (libLine_loop_tail hconv hgenC hpq an hanC hsgn_an han_side L_rest f.1 hf1C
        hLrest_mem hcr_rest hLrest_ord (fun _ ↦ hf1_pos)
        (fun h ↦ absurd hEv (Nat.not_even_iff_odd.mpr h))).add_right
        (U := {s(p', f.2), s(q', b_an)})
      have hrew : (s(f.1, an) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point))) +
          {s(p', f.2), s(q', b_an)} =
          s(p', f.2) ::ₘ s(f.1, an) ::ₘ s(q', b_an) ::ₘ
            (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)) := by
        rw [Multiset.cons_add, add_comm, Multiset.insert_eq_cons, Multiset.cons_add,
          Multiset.singleton_add, Multiset.cons_swap s(f.1, an) s(p', f.2)]
      rw [hrew] at htail
      refine htail.mono_pred (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, hlp₀⟩
      rw [linePotential_eq_zero_iff] at hlp₀ ⊢
      intro r hr
      rcases Multiset.mem_add.mp hr with hr0 | hr2
      · exact hlp₀ r hr0
      · rcases Multiset.mem_cons.mp hr2 with rfl | hr2'
        · exact hno_p'x f.2
        · rw [Multiset.mem_singleton.mp hr2']; exact hno_q'ban
    · have hflip2 : IsFlipOutcome s(p', an) s(f.1, f.2) s(p', f.1) s(f.2, an) := by
        rw [isFlipOutcome_iff]
        refine ⟨hcr_f2, p', an, f.1, f.2, rfl, rfl, Or.inl ?_⟩
        rw [Sym2.eq_swap (a := an) (b := f.2)]
      refine ReachableRI.step (flipStep_iff.mpr
        ⟨s(q', b_an) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)),
          s(p', an), s(f.1, f.2), s(p', f.1), s(f.2, an), hStep2, rfl, hflip2⟩) ?_
      have hcr_rest : ∀ e ∈ L_rest, LineCrossSeg (lineThrough e.1 e.2) s(f.2, an) := by
        intro e he; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        exact (hLorder 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.succ_pos j)).2
      have htail := (libLine_loop_tail hconv hgenC hpq an hanC hsgn_an han_side L_rest f.2 hf2C
        hLrest_mem hcr_rest hLrest_ord (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hOdd))
        (fun _ ↦ hf2_neg)).add_right (U := {s(p', f.1), s(q', b_an)})
      have hrew : (s(f.2, an) ::ₘ (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point))) +
          {s(p', f.1), s(q', b_an)} =
          s(p', f.1) ::ₘ s(f.2, an) ::ₘ s(q', b_an) ::ₘ
            (L_rest.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)) := by
        rw [Multiset.cons_add, add_comm, Multiset.insert_eq_cons, Multiset.cons_add,
          Multiset.singleton_add, Multiset.cons_swap s(f.2, an) s(p', f.1)]
      rw [hrew] at htail
      refine htail.mono_pred (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, hlp₀⟩
      rw [linePotential_eq_zero_iff] at hlp₀ ⊢
      intro r hr
      rcases Multiset.mem_add.mp hr with hr0 | hr2
      · exact hlp₀ r hr0
      · rcases Multiset.mem_cons.mp hr2 with rfl | hr2'
        · exact hno_p'x f.1
        · rw [Multiset.mem_singleton.mp hr2']; exact hno_q'ban

/-- Helper: given `k ≥ 2` and an ordered non-crossing family of segments `s(a i, b i)` crossing
`s(p, q)` at `tEmb i`, Lemma A.1 (`lem_triangleHide`) yields one of three initial crossings. -/
private theorem libLine_exists_init_cross {C : Finset Point}
    {p q : Point} (hp_out : p ∉ convexHull ℝ (C : Set Point))
    (hgen_pq : EuclideanSpace.InAffineGeneralPosition
      ((insert p (insert q C) : Finset Point) : Set Point))
    {k : ℕ} (hk2 : 2 ≤ k) {a b : Fin k → Point} {tEmb : Fin k ↪o ℝ}
    (haC : ∀ i : Fin k, a i ∈ C)
    (ht_spec_ab : ∀ i : Fin k, ∃ u : ℝ, 0 < tEmb i ∧ tEmb i < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - tEmb i) • p + tEmb i • q = (1 - u) • a i + u • b i)
    (hor_abi_pq : ∀ i : Fin k, orient (a i) (b i) p < 0 ∧ 0 < orient (a i) (b i) q)
    (hor_sep_lt : ∀ {i j : Fin k}, i < j →
      orient (a j) (b j) (a i) < 0 ∧ orient (a j) (b j) (b i) < 0 ∧
      0 < orient (a i) (b i) (a j) ∧ 0 < orient (a i) (b i) (b j)) :
    let i0 : Fin k := ⟨0, by omega⟩
    let ilast : Fin k := ⟨k - 1, by omega⟩
    SegCross s(p, a ilast) s(a i0, b i0) ∨
      SegCross s(q, a i0) s(a ilast, b ilast) ∨
      SegCross s(q, b i0) s(a ilast, b ilast) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  have hi0_lt : i0 < ilast := by change (0 : ℕ) < k - 1; omega
  have hsep0L := hor_sep_lt hi0_lt
  have hor_tri : orient (a i0) (b i0) (a ilast) ≠ 0 := hsep0L.2.2.1.ne'
  -- Show `segment ℝ p q` meets `interior (convexHull ℝ {a i0, b i0, a ilast})`!
  have htri_hit : (segment ℝ p q ∩
      interior (convexHull ℝ ({a i0, b i0, a ilast} : Set Point))).Nonempty := by
    obtain ⟨u0, ht0_0, ht0_1, hu0_0, hu0_1, hx0_eq⟩ := ht_spec_ab i0
    set x0 : Point := (1 - tEmb i0) • p + tEmb i0 • q
    have hx0_ab : x0 = (1 - u0) • a i0 + u0 • b i0 := hx0_eq
    have h1 : 0 < orient (b i0) (a ilast) x0 / orient (a i0) (b i0) (a ilast) := by
      have hcyc : orient (b i0) (a ilast) (a i0) = orient (a i0) (b i0) (a ilast) := by
        rw [orient_eq, orient_eq]; ring
      rw [hx0_ab, orient_affine_comb, orient_self_left, mul_zero, add_zero,
        hcyc, mul_div_cancel_right₀ _ hor_tri]; linarith
    have h2 : 0 < orient (a ilast) (a i0) x0 / orient (a i0) (b i0) (a ilast) := by
      have hcyc : orient (a ilast) (a i0) (b i0) = orient (a i0) (b i0) (a ilast) := by
        rw [orient_eq, orient_eq]; ring
      rw [hx0_ab, orient_affine_comb, orient_self_right, mul_zero, zero_add,
        hcyc, mul_div_cancel_right₀ _ hor_tri]; exact hu0_0
    have h3_x0 : orient (a i0) (b i0) x0 = 0 := by
      rw [hx0_ab, orient_affine_comb, orient_self_left, orient_self_right]; ring
    have h3_q : 0 < orient (a i0) (b i0) q / orient (a i0) (b i0) (a ilast) :=
      div_pos (hor_abi_pq i0).2 hsep0L.2.2.1
    set q1 := orient (b i0) (a ilast) q / orient (a i0) (b i0) (a ilast)
    set q2 := orient (a ilast) (a i0) q / orient (a i0) (b i0) (a ilast)
    set c1 := orient (b i0) (a ilast) x0 / orient (a i0) (b i0) (a ilast)
    set c2 := orient (a ilast) (a i0) x0 / orient (a i0) (b i0) (a ilast)
    set d1 := |q1| + 1
    set d2 := |q2| + 1
    set δ := min (1 / 2) (min (c1 / (2 * d1)) (c2 / (2 * d2)))
    have hd1 : 0 < d1 := by dsimp only [d1]; linarith [abs_nonneg q1]
    have hd2 : 0 < d2 := by dsimp only [d2]; linarith [abs_nonneg q2]
    have hδ0 : 0 < δ :=
      lt_min (by norm_num) (lt_min (div_pos h1 (by positivity)) (div_pos h2 (by positivity)))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set m : Point := (1 - δ) • x0 + δ • q
    refine ⟨m, ?_, (mem_interior_triangle_iff hor_tri).mpr ⟨?_, ?_, ?_⟩⟩
    · set tm := (1 - δ) * tEmb i0 + δ
      refine ⟨1 - tm, tm, ?_, ?_, by ring, ?_⟩
      · have := mul_lt_of_lt_one_right (show 0 < 1 - δ by linarith) ht0_1
        dsimp only [tm]; linarith
      · exact (add_pos (mul_pos (by linarith) ht0_0) hδ0).le
      · dsimp only [m, x0, tm]
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · dsimp only [m]; rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc]
      have hle1 : δ ≤ c1 / (2 * d1) := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have habs : -d1 < q1 := by have := neg_abs_le q1; dsimp only [d1]; linarith
      have hmul_le : δ * d1 ≤ c1 / 2 := by
        have := mul_le_mul_of_nonneg_right hle1 hd1.le
        have hsimp : c1 / (2 * d1) * d1 = c1 / 2 := by field_simp [hd1.ne']
        linarith
      change 0 < (1 - δ) * c1 + δ * q1
      nlinarith [mul_lt_mul_of_pos_left habs hδ0,
        mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - δ by linarith) h1.le]
    · dsimp only [m]; rw [orient_affine_comb, add_div, mul_div_assoc, mul_div_assoc]
      have hle2 : δ ≤ c2 / (2 * d2) := (min_le_right _ _).trans (min_le_right _ _)
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have habs : -d2 < q2 := by have := neg_abs_le q2; dsimp only [d2]; linarith
      have hmul_le : δ * d2 ≤ c2 / 2 := by
        have := mul_le_mul_of_nonneg_right hle2 hd2.le
        have hsimp : c2 / (2 * d2) * d2 = c2 / 2 := by field_simp [hd2.ne']
        linarith
      change 0 < (1 - δ) * c2 + δ * q2
      nlinarith [mul_lt_mul_of_pos_left habs hδ0,
        mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - δ by linarith) h2.le]
    · dsimp only [m]; rw [orient_affine_comb, h3_x0, mul_zero, zero_add, mul_div_assoc]
      exact mul_pos hδ0 h3_q
  obtain ⟨x_h, hx_h, y_h, hy_h, ⟨z_h, hz_seg, hz_int⟩⟩ := lem_triangleHide htri_hit
  obtain ⟨hz1, hz2, hz3⟩ := (mem_interior_triangle_iff hor_tri).mp hz_int
  obtain ⟨α_z, β_z, hαz0, hβz0, hαβz, hz_eq⟩ := hz_seg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_h hy_h
  let la := orient (b i0) (a ilast) z_h / orient (a i0) (b i0) (a ilast)
  let lb := orient (a ilast) (a i0) z_h / orient (a i0) (b i0) (a ilast)
  let lc := orient (a i0) (b i0) z_h / orient (a i0) (b i0) (a ilast)
  have hsum : la + lb + lc = 1 := by
    dsimp only [la, lb, lc]; field_simp [hor_tri]
    rw [orient_eq, orient_eq, orient_eq, orient_eq]; ring
  have hcomb : la • a i0 + lb • b i0 + lc • a ilast = z_h := by
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [la, lb, lc]; field_simp [hor_tri]
    rw [orient_eq, orient_eq, orient_eq, orient_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
  have hz_abi0 : 0 < orient (a i0) (b i0) z_h := by
    have := mul_pos hz3 hsep0L.2.2.1; rwa [div_mul_cancel₀ _ hor_tri] at this
  have hz_abL : orient (a ilast) (b ilast) z_h < 0 := by
    have hor_z : orient (a ilast) (b ilast) z_h =
        la * orient (a ilast) (b ilast) (a i0) + lb * orient (a ilast) (b ilast) (b i0) := by
      rw [← hcomb, orient_comb₃ _ _ _ _ _ hsum, orient_self_left]; ring
    rw [hor_z]
    exact add_neg (mul_neg_of_pos_of_neg hz1 hsep0L.1) (mul_neg_of_pos_of_neg hz2 hsep0L.2.1)
  rcases hx_h with hx_h | hx_h <;> rcases hy_h with hy_h | hy_h | hy_h <;>
    rw [hx_h, hy_h] at hz_eq
  · exfalso; rw [← hz_eq, orient_comb₂ _ _ _ _ hαβz, orient_self_left] at hz_abi0
    nlinarith [(hor_abi_pq i0).1]
  · exfalso; rw [← hz_eq, orient_comb₂ _ _ _ _ hαβz, orient_self_right] at hz_abi0
    nlinarith [(hor_abi_pq i0).1]
  · left; rw [segCross_mk, properCross_iff]
    have hleft : orient p (a ilast) (a i0) * orient p (a ilast) (b i0) < 0 := by
      have h1 : orient p (a ilast) z_h = 0 := by
        rw [← hz_eq, orient_comb₂ _ _ _ _ hαβz, orient_self_left, orient_self_right]; ring
      rw [← hcomb, orient_comb₃ _ _ _ _ _ hsum, orient_self_right] at h1
      have hne0 : orient p (a ilast) (a i0) ≠ 0 := by
        have hpaL : p ≠ a ilast := fun h ↦ by
          subst h; exact hp_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (haC ilast)))
        have hpai0 : p ≠ a i0 := fun h ↦ by
          subst h; exact hp_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (haC i0)))
        have haL_ai0 : a ilast ≠ a i0 := fun h ↦ by
          have := hsep0L.1; rw [h, orient_self_left] at this; exact lt_irrefl 0 this
        exact orient_ne_zero_of_inAffineGeneralPosition hgen_pq
          (Finset.mem_coe.mpr (by simp))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (haC ilast))))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (haC i0))))
          hpaL hpai0 haL_ai0
      have hmul : lb * (orient p (a ilast) (a i0) * orient p (a ilast) (b i0)) =
          -(la * (orient p (a ilast) (a i0) * orient p (a ilast) (a i0))) := by
        linear_combination orient p (a ilast) (a i0) * h1
      have hneg : lb * (orient p (a ilast) (a i0) * orient p (a ilast) (b i0)) < 0 := by
        rw [hmul]; exact neg_lt_zero.mpr (mul_pos hz1 (mul_self_pos.mpr hne0))
      exact neg_of_mul_neg_right hneg hz2.le
    exact ⟨hleft, mul_neg_of_neg_of_pos (hor_abi_pq i0).1 hsep0L.2.2.1⟩
  · right; left; rw [segCross_mk, properCross_iff]
    have hright : orient (a ilast) (b ilast) q * orient (a ilast) (b ilast) (a i0) < 0 :=
      mul_neg_of_pos_of_neg (hor_abi_pq ilast).2 hsep0L.1
    have hopp_b0 : orient q (a i0) (b i0) * orient q (a i0) (a ilast) < 0 := by
      have h1 : orient q (a i0) z_h = 0 := by
        rw [← hz_eq, orient_comb₂ _ _ _ _ hαβz, orient_self_left, orient_self_right]; ring
      rw [← hcomb, orient_comb₃ _ _ _ _ _ hsum, orient_self_right] at h1
      have hne0 : orient q (a i0) (b i0) ≠ 0 := by
        have hcyc : orient (a i0) (b i0) q = orient q (a i0) (b i0) := by
          rw [orient_eq, orient_eq]; ring
        intro h0; exact (hor_abi_pq i0).2.ne' (hcyc.trans h0)
      have hmul : lc * (orient q (a i0) (b i0) * orient q (a i0) (a ilast)) =
          -(lb * (orient q (a i0) (b i0) * orient q (a i0) (b i0))) := by
        linear_combination orient q (a i0) (b i0) * h1
      have hneg : lc * (orient q (a i0) (b i0) * orient q (a i0) (a ilast)) < 0 := by
        rw [hmul]; exact neg_lt_zero.mpr (mul_pos hz2 (mul_self_pos.mpr hne0))
      exact neg_of_mul_neg_right hneg hz3.le
    obtain ⟨u0, ht0_0, ht0_1, hu0_0, hu0_1, hx0_eq⟩ := ht_spec_ab i0
    obtain ⟨uL, htL_0, htL_1, huL_0, huL_1, hxL_eq⟩ := ht_spec_ab ilast
    have ht_lt : tEmb i0 < tEmb ilast := tEmb.strictMono hi0_lt
    have hrel_x : (1 - tEmb ilast) • p + tEmb ilast • q =
        ((1 - tEmb ilast) / (1 - tEmb i0)) • ((1 - tEmb i0) • p + tEmb i0 • q) +
        ((tEmb ilast - tEmb i0) / (1 - tEmb i0)) • q := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show 1 - tEmb i0 ≠ 0 by linarith)]; ring
    have hor_xL := congrArg (orient q (a i0)) hrel_x
    rw [hxL_eq, hx0_eq, orient_affine_comb,
      orient_comb₂ _ _ _ _ (by field_simp [(show 1 - tEmb i0 ≠ 0 by linarith)]; ring),
      orient_self_left, mul_zero, add_zero, orient_affine_comb, orient_self_right,
      mul_zero, zero_add] at hor_xL
    have hleft : orient q (a i0) (a ilast) * orient q (a i0) (b ilast) < 0 := by
      have hpos_coef : 0 < (1 - tEmb ilast) / (1 - tEmb i0) * u0 :=
        mul_pos (div_pos (by linarith) (by linarith)) hu0_0
      have h1 : uL * (orient q (a i0) (a ilast) * orient q (a i0) (b ilast)) =
          ((1 - tEmb ilast) / (1 - tEmb i0) * u0) *
            (orient q (a i0) (a ilast) * orient q (a i0) (b i0)) -
          (1 - uL) * (orient q (a i0) (a ilast) * orient q (a i0) (a ilast)) := by
        linear_combination orient q (a i0) (a ilast) * hor_xL
      have hneg1 : ((1 - tEmb ilast) / (1 - tEmb i0) * u0) *
          (orient q (a i0) (a ilast) * orient q (a i0) (b i0)) < 0 :=
        mul_neg_of_pos_of_neg hpos_coef (by rwa [mul_comm])
      have hnonneg2 :
          0 ≤ (1 - uL) * (orient q (a i0) (a ilast) * orient q (a i0) (a ilast)) :=
        mul_nonneg (by linarith) (mul_self_nonneg _)
      exact neg_of_mul_neg_right (by linarith) huL_0.le
    exact ⟨hleft, hright⟩
  · right; right; rw [segCross_mk, properCross_iff]
    have hright : orient (a ilast) (b ilast) q * orient (a ilast) (b ilast) (b i0) < 0 :=
      mul_neg_of_pos_of_neg (hor_abi_pq ilast).2 hsep0L.2.1
    have hopp_a0 : orient q (b i0) (a i0) * orient q (b i0) (a ilast) < 0 := by
      have h1 : orient q (b i0) z_h = 0 := by
        rw [← hz_eq, orient_comb₂ _ _ _ _ hαβz, orient_self_left, orient_self_right]; ring
      rw [← hcomb, orient_comb₃ _ _ _ _ _ hsum, orient_self_right] at h1
      have hne0 : orient q (b i0) (a i0) ≠ 0 := by
        have hcyc : orient (a i0) (b i0) q = -orient q (b i0) (a i0) := by
          rw [orient_eq, orient_eq]; ring
        intro h0; exact (hor_abi_pq i0).2.ne' (by rw [hcyc, h0, neg_zero])
      have hmul : lc * (orient q (b i0) (a i0) * orient q (b i0) (a ilast)) =
          -(la * (orient q (b i0) (a i0) * orient q (b i0) (a i0))) := by
        linear_combination orient q (b i0) (a i0) * h1
      have hneg : lc * (orient q (b i0) (a i0) * orient q (b i0) (a ilast)) < 0 := by
        rw [hmul]; exact neg_lt_zero.mpr (mul_pos hz1 (mul_self_pos.mpr hne0))
      exact neg_of_mul_neg_right hneg hz3.le
    obtain ⟨u0, ht0_0, ht0_1, hu0_0, hu0_1, hx0_eq⟩ := ht_spec_ab i0
    obtain ⟨uL, htL_0, htL_1, huL_0, huL_1, hxL_eq⟩ := ht_spec_ab ilast
    have ht_lt : tEmb i0 < tEmb ilast := tEmb.strictMono hi0_lt
    have hrel_x : (1 - tEmb ilast) • p + tEmb ilast • q =
        ((1 - tEmb ilast) / (1 - tEmb i0)) • ((1 - tEmb i0) • p + tEmb i0 • q) +
        ((tEmb ilast - tEmb i0) / (1 - tEmb i0)) • q := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(show 1 - tEmb i0 ≠ 0 by linarith)]; ring
    have hor_xL := congrArg (orient q (b i0)) hrel_x
    rw [hxL_eq, hx0_eq, orient_affine_comb,
      orient_comb₂ _ _ _ _ (by field_simp [(show 1 - tEmb i0 ≠ 0 by linarith)]; ring),
      orient_self_left, mul_zero, add_zero, orient_affine_comb, orient_self_right,
      mul_zero, add_zero] at hor_xL
    have hleft : orient q (b i0) (a ilast) * orient q (b i0) (b ilast) < 0 := by
      have hpos_coef : 0 < (1 - tEmb ilast) / (1 - tEmb i0) * (1 - u0) :=
        mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
      have h1 : uL * (orient q (b i0) (a ilast) * orient q (b i0) (b ilast)) =
          ((1 - tEmb ilast) / (1 - tEmb i0) * (1 - u0)) *
            (orient q (b i0) (a ilast) * orient q (b i0) (a i0)) -
          (1 - uL) * (orient q (b i0) (a ilast) * orient q (b i0) (a ilast)) := by
        linear_combination orient q (b i0) (a ilast) * hor_xL
      have hneg1 : ((1 - tEmb ilast) / (1 - tEmb i0) * (1 - u0)) *
          (orient q (b i0) (a ilast) * orient q (b i0) (a i0)) < 0 :=
        mul_neg_of_pos_of_neg hpos_coef (by rwa [mul_comm])
      have hnonneg2 :
          0 ≤ (1 - uL) * (orient q (b i0) (a ilast) * orient q (b i0) (a ilast)) :=
        mul_nonneg (by linarith) (mul_self_nonneg _)
      exact neg_of_mul_neg_right (by linarith) huL_0.le
    exact ⟨hleft, hright⟩
  · exfalso; rw [← hz_eq, orient_comb₂ _ _ _ _ hαβz, orient_self_left] at hz_abL
    nlinarith [(hor_abi_pq ilast).2]

/-- Clean (crossing-free) case of Lemma 4.2 (`lem:libLine`): given a crossing-free matching `A` on
convex `C` whose segments all cross `lineThrough p q`, liberates `lineThrough p q` in `≤ A.card`
RI flips. -/
private theorem libLine_clean {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {p q : Point} (hp_out : p ∉ convexHull ℝ (C : Set Point))
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hpq : p ≠ q)
    (hTTI : (openSegment ℝ p q ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (hgen_pq : EuclideanSpace.InAffineGeneralPosition
      ((insert p (insert q C) : Finset Point) : Set Point))
    (A : Multiset (Sym2 Point)) (hvA : IsValidMultigraph C A) (hMA : IsMatching A)
    (hcfA : CrossingFree A) (hAlc : ∀ s ∈ A, LineCrossSeg (lineThrough p q) s) :
    ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0)
      (s(p, q) ::ₘ A) A.card := by
  classical
  set k := A.card
  by_cases hk0 : k = 0
  · have hA0 : A = 0 := Multiset.card_eq_zero.mp hk0
    subst hA0
    refine ReachableRI.done ?_
    rw [linePotential_eq_zero_iff]; intro r hr
    rw [Multiset.mem_singleton.mp hr, lineCrossSeg_lineThrough_iff hpq,
      orient_self_left, zero_mul]
    exact lt_irrefl 0
  by_cases hk1 : k = 1
  · obtain ⟨s₀, hA_eq⟩ := Multiset.card_eq_one.mp hk1
    rw [hk1, hA_eq]
    change ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0)
      (s(p, q) ::ₘ {s₀}) (0 + 1)
    induction s₀ using Sym2.ind with | _ a₀ b₀ =>
    have hs₀A : s(a₀, b₀) ∈ A := by rw [hA_eq]; simp
    have hcr := segCross_of_lineCross_TTI hp_out hq_out hpq hTTI
      (hvA.mem_endpoints hs₀A (by simp)) (hvA.mem_endpoints hs₀A (by simp)) (hAlc _ hs₀A)
    have hflip : IsFlipOutcome s(p, q) s(a₀, b₀) s(p, a₀) s(q, b₀) :=
      (isFlipOutcome_iff ..).mpr ⟨hcr, p, q, a₀, b₀, rfl, rfl, Or.inl rfl⟩
    have hrew : s(p, q) ::ₘ {s(a₀, b₀)} = s(p, q) ::ₘ s(a₀, b₀) ::ₘ 0 := rfl
    refine ReachableRI.step (flipStep_iff.mpr
      ⟨0, s(p, q), s(a₀, b₀), s(p, a₀), s(q, b₀), hrew, rfl, hflip⟩) (ReachableRI.done ?_)
    rw [linePotential_eq_zero_iff]; intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hr'
    · rw [lineCrossSeg_lineThrough_iff hpq, orient_self_left, zero_mul]; exact lt_irrefl 0
    · rw [Multiset.mem_singleton.mp hr', lineCrossSeg_lineThrough_iff hpq, orient_self_right,
        zero_mul]; exact lt_irrefl 0
  have hk2 : 2 ≤ k := by omega
  have hcrA : ∀ s ∈ A, SegCross s(p, q) s := fun s hs ↦ by
    induction s using Sym2.ind with | _ x y =>
    exact segCross_of_lineCross_TTI hp_out hq_out hpq hTTI
      (hvA.mem_endpoints hs (by simp)) (hvA.mem_endpoints hs (by simp)) (hAlc _ hs)
  have hnodup : A.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro s
    by_cases hs : s ∈ A
    · induction s using Sym2.ind with | _ x y =>
      have hdeg := (isMatching_iff_vertexDegree_le_one.mp hMA) x
      rw [vertexDegree_eq_card_filter] at hdeg
      have hle : Multiset.count s(x, y) A ≤ (A.filter (fun r ↦ x ∈ r)).card := by
        have h1 : Multiset.count s(x, y) (A.filter (fun r ↦ x ∈ r)) =
            Multiset.count s(x, y) A := by
          rw [Multiset.count_filter, ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h)]
        rw [← h1]; exact Multiset.count_le_card _ _
      omega
    · rw [Multiset.count_eq_zero.mpr hs]; exact Nat.zero_le 1
  let tOf : Sym2 Point → ℝ := fun s ↦
    if h : SegCross s(p, q) s then
      have hab : s(s.out.1, s.out.2) = s := Quot.out_eq s
      have hpc : ProperCross p q s.out.1 s.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
      hpc.exists_inter_params.choose
    else 0
  have htOf_spec : ∀ s, (h : SegCross s(p, q) s) →
      ∃ u : ℝ, 0 < tOf s ∧ tOf s < 1 ∧ 0 < u ∧ u < 1 ∧
        (1 - tOf s) • p + tOf s • q = (1 - u) • s.out.1 + u • s.out.2 := by
    intro s h; dsimp only [tOf]; split_ifs
    have hab : s(s.out.1, s.out.2) = s := Quot.out_eq s
    have hpc : ProperCross p q s.out.1 s.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
    exact hpc.exists_inter_params.choose_spec
  have htOf_inj : Set.InjOn tOf {s | s ∈ A} := by
    intro s₁ hs₁ s₂ hs₂ hteq
    by_contra hne
    obtain ⟨u₁, _, _, hu10, hu11, h1⟩ := htOf_spec s₁ (hcrA s₁ hs₁)
    obtain ⟨u₂, _, _, hu20, hu21, h2⟩ := htOf_spec s₂ (hcrA s₂ hs₂)
    have heq_m : (1 - u₁) • s₁.out.1 + u₁ • s₁.out.2 = (1 - u₂) • s₂.out.1 + u₂ • s₂.out.2 := by
      rw [← h1, hteq, h2]
    have h1_eq : s(s₁.out.1, s₁.out.2) = s₁ := Quot.out_eq s₁
    have h2_eq : s(s₂.out.1, s₂.out.2) = s₂ := Quot.out_eq s₂
    have hcr12 : SegCross s₁ s₂ := by
      rw [← h1_eq, ← h2_eq]
      exact segCross_of_inter_params_gen hvA.generalPosition
        (Finset.mem_coe.mpr (hvA.mem_endpoints (h1_eq.symm ▸ hs₁) (by simp)))
        (Finset.mem_coe.mpr (hvA.mem_endpoints (h1_eq.symm ▸ hs₁) (by simp)))
        (Finset.mem_coe.mpr (hvA.mem_endpoints (h2_eq.symm ▸ hs₂) (by simp)))
        (Finset.mem_coe.mpr (hvA.mem_endpoints (h2_eq.symm ▸ hs₂) (by simp)))
        (Sym2.mk_isDiag_iff.not.mp (hvA.not_isDiag (h1_eq.symm ▸ hs₁)))
        (Sym2.mk_isDiag_iff.not.mp (hvA.not_isDiag (h2_eq.symm ▸ hs₂)))
        (by rw [h1_eq, h2_eq]; exact hne) hu10 hu11 hu20 hu21 heq_m
    exact crossingFree_iff.mp hcfA s₁ hs₁ s₂ hs₂ hcr12
  let Afin : Finset (Sym2 Point) := A.toFinset
  have hAfin_card : Afin.card = k := by
    dsimp only [Afin, k]; exact Multiset.toFinset_card_of_nodup hnodup
  let tSet : Finset ℝ := Afin.image tOf
  have htSet_card : tSet.card = k := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h ↦ htOf_inj (Multiset.mem_toFinset.mp hx)
      (Multiset.mem_toFinset.mp hy) h), hAfin_card]
  let tEmb : Fin k ↪o ℝ := tSet.orderEmbOfFin htSet_card
  have hseg_of_i : ∀ i : Fin k, ∃ s ∈ A, tOf s = tEmb i := fun i ↦ by
    have hi : tEmb i ∈ tSet := Finset.orderEmbOfFin_mem tSet htSet_card i
    obtain ⟨s, hs, hts⟩ := Finset.mem_image.mp hi
    exact ⟨s, Multiset.mem_toFinset.mp hs, hts⟩
  let seg : Fin k → Sym2 Point := fun i ↦ (hseg_of_i i).choose
  have hseg_mem : ∀ i : Fin k, seg i ∈ A := fun i ↦ (hseg_of_i i).choose_spec.1
  have hseg_t : ∀ i : Fin k, tOf (seg i) = tEmb i := fun i ↦ (hseg_of_i i).choose_spec.2
  have hseg_inj : Function.Injective seg := fun i j hij ↦
    tEmb.injective (by rw [← hseg_t i, ← hseg_t j, hij])
  have hA_eq_map : A = Finset.univ.val.map seg := by
    have h1 : Afin = Finset.univ.image seg := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs; rw [Finset.mem_image]
        have hts : tOf s ∈ tSet := Finset.mem_image_of_mem tOf hs
        have hmem_range : tOf s ∈ Set.range tEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hts
        obtain ⟨i, hi⟩ := hmem_range
        refine ⟨i, Finset.mem_univ i, htOf_inj (hseg_mem i) (Multiset.mem_toFinset.mp hs)
          (by rw [hseg_t i, hi])⟩
      · rw [Finset.card_image_of_injective _ hseg_inj, Finset.card_fin, hAfin_card]
    have hnodup_map : (Finset.univ.val.map seg).Nodup :=
      Multiset.Nodup.map hseg_inj Finset.univ.nodup
    have h2 : A.toFinset = (Finset.univ.val.map seg).toFinset := by
      change Afin = _; rw [h1]; ext x; simp
    rw [← Multiset.dedup_eq_self.mpr hnodup, ← Multiset.toFinset_val A,
      ← Multiset.dedup_eq_self.mpr hnodup_map, ← Multiset.toFinset_val (Finset.univ.val.map seg)]
    exact congrArg Finset.val h2
  have horient_seg : ∀ i : Fin k, ∃ x y : Point, seg i = s(x, y) ∧
      0 < orient p q x ∧ orient p q y < 0 := fun i ↦ by
    have hlc := hAlc (seg i) (hseg_mem i)
    have h := Quot.out_eq (seg i)
    rw [← h, lineCrossSeg_lineThrough_iff hpq] at hlc
    rcases lt_or_gt_of_ne (show orient p q (seg i).out.1 ≠ 0 from fun h0 ↦ by
        rw [h0, zero_mul] at hlc; exact lt_irrefl 0 hlc) with hneg | hpos
    · exact ⟨(seg i).out.2, (seg i).out.1, h.symm.trans Sym2.eq_swap, by nlinarith, hneg⟩
    · exact ⟨(seg i).out.1, (seg i).out.2, h.symm, hpos, by nlinarith⟩
  let a : Fin k → Point := fun i ↦ (horient_seg i).choose
  let b : Fin k → Point := fun i ↦ (horient_seg i).choose_spec.choose
  have hseg_ab : ∀ i : Fin k, seg i = s(a i, b i) :=
    fun i ↦ (horient_seg i).choose_spec.choose_spec.1
  have ha_pos : ∀ i : Fin k, 0 < orient p q (a i) :=
    fun i ↦ (horient_seg i).choose_spec.choose_spec.2.1
  have hb_neg : ∀ i : Fin k, orient p q (b i) < 0 :=
    fun i ↦ (horient_seg i).choose_spec.choose_spec.2.2
  have haC : ∀ i : Fin k, a i ∈ C := fun i ↦
    hvA.mem_endpoints (hseg_ab i ▸ hseg_mem i) (by simp)
  have hbC : ∀ i : Fin k, b i ∈ C := fun i ↦
    hvA.mem_endpoints (hseg_ab i ▸ hseg_mem i) (by simp)
  have hab_ne : ∀ i : Fin k, a i ≠ b i := fun i h ↦ by
    linarith [ha_pos i, hb_neg i, h ▸ ha_pos i]
  have ht_spec_ab : ∀ i : Fin k, ∃ u : ℝ, 0 < tEmb i ∧ tEmb i < 1 ∧ 0 < u ∧ u < 1 ∧
      (1 - tEmb i) • p + tEmb i • q = (1 - u) • a i + u • b i := by
    intro i
    obtain ⟨u, ht0, ht1, hu0, hu1, hxeq⟩ := htOf_spec (seg i) (hcrA (seg i) (hseg_mem i))
    rw [hseg_t i] at ht0 ht1 hxeq
    have hpair := Sym2.eq_iff.mp ((Quot.out_eq (seg i)).trans (hseg_ab i))
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u, ht0, ht1, hu0, hu1, by rw [← h1, ← h2]; exact hxeq⟩
    · refine ⟨1 - u, ht0, ht1, by linarith, by linarith, ?_⟩
      change _ = _ at hxeq; rw [hxeq]; rw [show (Quot.out (seg i)).1 = b i from h1,
        show (Quot.out (seg i)).2 = a i from h2]
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hor_abi_pq : ∀ i : Fin k, orient (a i) (b i) p < 0 ∧ 0 < orient (a i) (b i) q := by
    intro i
    obtain ⟨u, ht0, ht1, _, _, hxeq⟩ := ht_spec_ab i
    have h1 : orient (a i) (b i) ((1 - tEmb i) • p + tEmb i • q) = 0 := by
      rw [hxeq, orient_affine_comb, orient_self_left, orient_self_right]; ring
    rw [orient_affine_comb] at h1
    have hdet : orient (a i) (b i) q - orient (a i) (b i) p =
        orient p q (a i) - orient p q (b i) := by
      rw [orient_eq, orient_eq, orient_eq, orient_eq]; ring
    have hdiff_pos : 0 < orient (a i) (b i) q - orient (a i) (b i) p := by
      linarith [ha_pos i, hb_neg i]
    constructor <;> nlinarith
  have hdisj_end : ∀ {i j : Fin k}, i ≠ j → ∀ x ∈ seg i, x ∉ seg j := by
    intro i j hij x hxi hxj
    have hdeg := (isMatching_iff_vertexDegree_le_one.mp hMA) x
    have hle : (seg i ::ₘ {seg j} : Multiset (Sym2 Point)) ≤ A := by
      rw [hA_eq_map]
      have hval := Finset.val_le_iff.mpr (Finset.subset_univ ({i, j} : Finset (Fin k)))
      have hnot : i ∉ ({j} : Finset (Fin k)) := by simp [hij]
      have hins : ({i, j} : Finset (Fin k)).val = i ::ₘ ({j} : Multiset (Fin k)) := by
        rw [Finset.insert_val_of_notMem hnot]; rfl
      rw [hins] at hval
      have hmap := Multiset.map_le_map (f := seg) hval
      simpa using hmap
    have hfilt := Multiset.card_le_card (Multiset.filter_le_filter (fun s ↦ x ∈ s) hle)
    rw [vertexDegree_eq_card_filter] at hdeg
    have h2 : ((seg i ::ₘ {seg j} : Multiset (Sym2 Point)).filter (fun s ↦ x ∈ s)).card = 2 := by
      rw [Multiset.filter_cons_of_pos (p := fun s ↦ x ∈ s) {seg j} hxi, Multiset.filter_singleton]
      simp only [hxj, ↓reduceIte, Multiset.card_cons, Multiset.card_singleton]
    omega
  have hor_sep_lt : ∀ {i j : Fin k}, i < j →
      orient (a j) (b j) (a i) < 0 ∧ orient (a j) (b j) (b i) < 0 ∧
      0 < orient (a i) (b i) (a j) ∧ 0 < orient (a i) (b i) (b j) := by
    intro i j hij
    have ht_lt : tEmb i < tEmb j := tEmb.strictMono hij
    obtain ⟨ui, hti0, hti1, hui0, hui1, hxi⟩ := ht_spec_ab i
    obtain ⟨uj, htj0, htj1, huj0, huj1, hxj⟩ := ht_spec_ab j
    have hxi_j : orient (a j) (b j) ((1 - ui) • a i + ui • b i) < 0 := by
      rw [← hxi, orient_affine_comb]
      have hxj0 : orient (a j) (b j) ((1 - tEmb j) • p + tEmb j • q) = 0 := by
        rw [hxj, orient_affine_comb, orient_self_left, orient_self_right]; ring
      rw [orient_affine_comb] at hxj0
      have ⟨hpj, hqj⟩ := hor_abi_pq j; nlinarith
    have hxj_i : 0 < orient (a i) (b i) ((1 - uj) • a j + uj • b j) := by
      rw [← hxj, orient_affine_comb]
      have hxi0 : orient (a i) (b i) ((1 - tEmb i) • p + tEmb i • q) = 0 := by
        rw [hxi, orient_affine_comb, orient_self_left, orient_self_right]; ring
      rw [orient_affine_comb] at hxi0
      have ⟨hpi, hqi⟩ := hor_abi_pq i; nlinarith
    have hno_lc_ij : ¬ LineCrossSeg (lineThrough (a j) (b j)) s(a i, b i) := by
      rw [lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvA.generalPosition
        (haC j) (hbC j) (haC i) (hbC i) (hab_ne j)]
      exact crossingFree_iff.mp hcfA _ (hseg_ab j ▸ hseg_mem j) _ (hseg_ab i ▸ hseg_mem i)
    have hno_lc_ji : ¬ LineCrossSeg (lineThrough (a i) (b i)) s(a j, b j) := by
      rw [lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvA.generalPosition
        (haC i) (hbC i) (haC j) (hbC j) (hab_ne i)]
      exact crossingFree_iff.mp hcfA _ (hseg_ab i ▸ hseg_mem i) _ (hseg_ab j ▸ hseg_mem j)
    rw [lineCrossSeg_lineThrough_iff (hab_ne j)] at hno_lc_ij
    rw [lineCrossSeg_lineThrough_iff (hab_ne i)] at hno_lc_ji
    push Not at hno_lc_ij hno_lc_ji
    have hne_or : ∀ (u v : Fin k) (x : Point), u ≠ v → x ∈ C → x ∈ seg u →
        orient (a v) (b v) x ≠ 0 := by
      intro u v x huv hxC hxu
      have hnot := hdisj_end huv x hxu
      rw [hseg_ab v, Sym2.mem_iff] at hnot; push Not at hnot
      exact orient_ne_zero_of_inAffineGeneralPosition hvA.generalPosition
        (Finset.mem_coe.mpr (haC v)) (Finset.mem_coe.mpr (hbC v)) (Finset.mem_coe.mpr hxC)
        (hab_ne v) hnot.1.symm hnot.2.symm
    have hne_aj_ai := hne_or i j (a i) (ne_of_lt hij) (haC i) (by rw [hseg_ab i]; simp)
    have hne_aj_bi := hne_or i j (b i) (ne_of_lt hij) (hbC i) (by rw [hseg_ab i]; simp)
    have hne_ai_aj := hne_or j i (a j) (ne_of_gt hij) (haC j) (by rw [hseg_ab j]; simp)
    have hne_ai_bj := hne_or j i (b j) (ne_of_gt hij) (hbC j) (by rw [hseg_ab j]; simp)
    rw [orient_affine_comb] at hxi_j hxj_i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne_aj_ai with h | h
      · exact h
      · exfalso; have : 0 ≤ orient (a j) (b j) (b i) := by nlinarith
        nlinarith
    · rcases lt_or_gt_of_ne hne_aj_bi with h | h
      · exact h
      · exfalso; have : 0 ≤ orient (a j) (b j) (a i) := by nlinarith
        nlinarith
    · rcases lt_or_gt_of_ne hne_ai_aj with h | h
      · exfalso; have : orient (a i) (b i) (b j) ≤ 0 := by nlinarith
        nlinarith
      · exact h
    · rcases lt_or_gt_of_ne hne_ai_bj with h | h
      · exfalso; have : orient (a i) (b i) (a j) ≤ 0 := by nlinarith
        nlinarith
      · exact h
  let i0 : Fin k := ⟨0, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  have hwin := libLine_exists_init_cross hp_out hgen_pq hk2 haC ht_spec_ab hor_abi_pq hor_sep_lt
  have huniv_fwd : (Finset.univ : Finset (Fin k)).val =
      ilast ::ₘ ((List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨i.val, by omega⟩ : Fin k)) : Multiset (Fin k)) := by
    have hnod1 : ((List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨i.val, by omega⟩ : Fin k))).Nodup :=
      (List.nodup_finRange _).map (fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hnot : ilast ∉ (List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨i.val, by omega⟩ : Fin k)) := by
      simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
      intro i h; have := congrArg Fin.val h; dsimp [ilast] at this; omega
    have hnod2 := Multiset.nodup_cons.mpr ⟨Multiset.mem_coe.not.mpr hnot,
      Multiset.coe_nodup.mpr hnod1⟩
    rw [Multiset.ext]; intro x
    have hcnt1 : Multiset.count x (Finset.univ : Finset (Fin k)).val = 1 := by simp
    rw [hcnt1]
    have hmem2 : x ∈ ilast ::ₘ ((List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨i.val, by omega⟩ : Fin k)) : Multiset (Fin k)) := by
      by_cases hx : x = ilast
      · rw [hx]; exact Multiset.mem_cons_self _ _
      · refine Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.mem_map.mpr
          ⟨⟨x.val, by have := x.isLt; have : x.val ≠ k - 1 := fun h ↦ hx (Fin.ext h); omega⟩,
            List.mem_finRange _, rfl⟩))
    have hle1 := Multiset.nodup_iff_count_le_one.mp hnod2 x
    have hpos := Multiset.count_pos.mpr hmem2
    omega
  have huniv_rev : (Finset.univ : Finset (Fin k)).val =
      i0 ::ₘ ((List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨k - 1 - i.val, by omega⟩ : Fin k)) : Multiset (Fin k)) := by
    have hnod1 : ((List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨k - 1 - i.val, by omega⟩ : Fin k))).Nodup :=
      (List.nodup_finRange _).map (fun x y h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega))
    have hnot : i0 ∉ (List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨k - 1 - i.val, by omega⟩ : Fin k)) := by
      simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
      intro i h; have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hnod2 := Multiset.nodup_cons.mpr ⟨Multiset.mem_coe.not.mpr hnot,
      Multiset.coe_nodup.mpr hnod1⟩
    rw [Multiset.ext]; intro x
    have hcnt1 : Multiset.count x (Finset.univ : Finset (Fin k)).val = 1 := by simp
    rw [hcnt1]
    have hmem2 : x ∈ i0 ::ₘ ((List.finRange (k - 1)).map
        (fun i : Fin (k - 1) ↦ (⟨k - 1 - i.val, by omega⟩ : Fin k)) : Multiset (Fin k)) := by
      by_cases hx : x = i0
      · rw [hx]; exact Multiset.mem_cons_self _ _
      · refine Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.mem_map.mpr
          ⟨⟨k - 1 - x.val, by have := x.isLt; have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); omega⟩,
            List.mem_finRange _, Fin.ext (by dsimp; have := x.isLt; omega)⟩))
    have hle1 := Multiset.nodup_iff_count_le_one.mp hnod2 x
    have hpos := Multiset.count_pos.mpr hmem2
    omega
  rcases hwin with hcr_paL | hcr_qa0 | hcr_qb0
  · let L_fwd : List (Point × Point) :=
      (List.finRange (k - 1)).map (fun i ↦ (a ⟨i.val, by omega⟩, b ⟨i.val, by omega⟩))
    have hA_split : A = s(a ilast, b ilast) ::ₘ
        (L_fwd.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)) := by
      rw [hA_eq_map, ← hseg_ab ilast, huniv_fwd, Multiset.map_cons]
      congr 1; dsimp only [L_fwd]; rw [Multiset.map_coe, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro i _; exact hseg_ab ⟨i.val, by omega⟩
    refine libLine_run_from_cross hconv hvA.generalPosition hpq hk2 hcrA p q (a ilast) (b ilast) 1
      rfl (haC ilast) (by simpa using ha_pos ilast) L_fwd (by simp [L_fwd]) hA_split ?_ ?_ ?_
    · intro e he; dsimp only [L_fwd] at he; obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact ⟨haC _, hbC _, hab_ne _, by simpa using ha_pos _, by simpa using hb_neg _⟩
    · intro i j hi hj hij
      have hj' : j < k - 1 := by
        simp only [L_fwd, List.length_map, List.length_finRange] at hj; exact hj
      simp only [L_fwd, List.getElem_map, List.getElem_finRange]
      have hsep1 := hor_sep_lt (show (⟨i, by omega⟩ : Fin k) < ⟨j, by omega⟩ from hij)
      have hsep2 := hor_sep_lt (show (⟨j, by omega⟩ : Fin k) < ilast from hj')
      constructor <;> rw [lineCrossSeg_lineThrough_iff (hab_ne _)]
      · exact mul_neg_of_neg_of_pos hsep1.1 hsep2.2.2.1
      · exact mul_neg_of_neg_of_pos hsep1.2.1 hsep2.2.2.1
    · simp only [L_fwd, List.getElem_map, List.getElem_finRange]; exact hcr_paL
  · let L_rev : List (Point × Point) :=
      (List.finRange (k - 1)).map
        (fun i ↦ (a ⟨k - 1 - i.val, by omega⟩, b ⟨k - 1 - i.val, by omega⟩))
    have hA_split : A = s(a i0, b i0) ::ₘ
        (L_rev.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)) := by
      rw [hA_eq_map, ← hseg_ab i0, huniv_rev, Multiset.map_cons]
      congr 1; dsimp only [L_rev]; rw [Multiset.map_coe, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro i _; exact hseg_ab ⟨k - 1 - i.val, by omega⟩
    refine libLine_run_from_cross hconv hvA.generalPosition hpq hk2 hcrA q p (a i0) (b i0) 1
      Sym2.eq_swap (haC i0) (by simpa using ha_pos i0) L_rev (by simp [L_rev]) hA_split ?_ ?_ ?_
    · intro e he; dsimp only [L_rev] at he; obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact ⟨haC _, hbC _, hab_ne _, by simpa using ha_pos _, by simpa using hb_neg _⟩
    · intro i j hi hj hij
      have hj' : j < k - 1 := by
        simp only [L_rev, List.length_map, List.length_finRange] at hj; exact hj
      simp only [L_rev, List.getElem_map, List.getElem_finRange]
      have hsep1 := hor_sep_lt
        (Fin.mk_lt_mk.mpr (by omega) : (⟨k - 1 - j, by omega⟩ : Fin k) < ⟨k - 1 - i, by omega⟩)
      have hsep2 := hor_sep_lt
        (Fin.mk_lt_mk.mpr (by omega) : i0 < (⟨k - 1 - j, by omega⟩ : Fin k))
      constructor <;> rw [lineCrossSeg_lineThrough_iff (hab_ne _)]
      · exact mul_neg_of_pos_of_neg hsep1.2.2.1 hsep2.1
      · exact mul_neg_of_pos_of_neg hsep1.2.2.2 hsep2.1
    · simp only [L_rev, List.getElem_map, List.getElem_finRange]; exact hcr_qa0
  · let L_rev' : List (Point × Point) :=
      (List.finRange (k - 1)).map
        (fun i ↦ (b ⟨k - 1 - i.val, by omega⟩, a ⟨k - 1 - i.val, by omega⟩))
    have hA_split : A = s(b i0, a i0) ::ₘ
        (L_rev'.map (fun e ↦ s(e.1, e.2)) : Multiset (Sym2 Point)) := by
      rw [hA_eq_map, Sym2.eq_swap (a := b i0) (b := a i0), ← hseg_ab i0,
        huniv_rev, Multiset.map_cons]
      congr 1; dsimp only [L_rev']; rw [Multiset.map_coe, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_apply]
      rw [hseg_ab ⟨k - 1 - i.val, by omega⟩]; exact Sym2.eq_swap
    refine libLine_run_from_cross hconv hvA.generalPosition hpq hk2 hcrA q p (b i0) (a i0) (-1)
      Sym2.eq_swap (hbC i0) (by linarith [hb_neg i0]) L_rev' (by simp [L_rev']) hA_split ?_ ?_ ?_
    · intro e he; dsimp only [L_rev'] at he; obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact ⟨hbC _, haC _, (hab_ne _).symm,
        by linarith [hb_neg ⟨k - 1 - i.val, by omega⟩],
        by linarith [ha_pos ⟨k - 1 - i.val, by omega⟩]⟩
    · intro i j hi hj hij
      have hj' : j < k - 1 := by
        simp only [L_rev', List.length_map, List.length_finRange] at hj; exact hj
      simp only [L_rev', List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hsep1 := hor_sep_lt
        (Fin.mk_lt_mk.mpr (by omega) : (⟨k - 1 - j, by omega⟩ : Fin k) < ⟨k - 1 - i, by omega⟩)
      have hsep2 := hor_sep_lt
        (Fin.mk_lt_mk.mpr (by omega) : i0 < (⟨k - 1 - j, by omega⟩ : Fin k))
      constructor <;> rw [lineCrossSeg_lineThrough_iff (hab_ne _).symm]
      · have h1 := orient_swap_left (a ⟨k - 1 - j, by omega⟩) (b ⟨k - 1 - j, by omega⟩)
          (b ⟨k - 1 - i, by omega⟩)
        have h2 := orient_swap_left (a ⟨k - 1 - j, by omega⟩) (b ⟨k - 1 - j, by omega⟩) (b i0)
        rw [h1, h2]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsep1.2.2.2) (neg_pos.mpr hsep2.2.1)
      · have h1 := orient_swap_left (a ⟨k - 1 - j, by omega⟩) (b ⟨k - 1 - j, by omega⟩)
          (a ⟨k - 1 - i, by omega⟩)
        have h2 := orient_swap_left (a ⟨k - 1 - j, by omega⟩) (b ⟨k - 1 - j, by omega⟩) (b i0)
        rw [h1, h2]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsep1.2.2.1) (neg_pos.mpr hsep2.2.1)
    · simp only [L_rev', List.getElem_map, List.getElem_finRange]
      rwa [Sym2.eq_swap (a := b ilast) (b := a ilast)]

/-- **Lemma 4.2 (`lem:libLine`)**: Given a matching `S` of `n` segments on a convex point set `C`,
and a separating segment `s(p, q)` (`p, q ∉ convexHull ℝ C`,
`(openSegment ℝ p q ∩ convexHull ℝ C).Nonempty`), there exists a removal-and-insertion-choice flip
sequence of length at most `S.card` on `s(p, q) ::ₘ S` reaching a multigraph with zero segments
crossing `lineThrough p q`. -/
theorem lem_libLine {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {p q : Point} (hp_out : p ∉ convexHull ℝ (C : Set Point))
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hpq : p ≠ q)
    (hTTI : (openSegment ℝ p q ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph C S)
    (hgen_pq : EuclideanSpace.InAffineGeneralPosition
      ((insert p (insert q C) : Finset Point) : Set Point))
    (hM : IsMatching S) :
    ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0)
      (s(p, q) ::ₘ S) S.card := by
  classical
  let S_nc := S.filter (fun s ↦ ¬ LineCrossSeg (lineThrough p q) s)
  let S_cr := S.filter (fun s ↦ LineCrossSeg (lineThrough p q) s)
  have hS_sp : S = S_nc + S_cr := by
    rw [add_comm]; exact (Multiset.filter_add_not _ S).symm
  suffices hcr_full : ∀ (m : ℕ) (A : Multiset (Sym2 Point)),
      A.card ≤ m → IsValidMultigraph C A → IsMatching A →
      (∀ s ∈ A, LineCrossSeg (lineThrough p q) s) →
      ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0) (s(p, q) ::ₘ A) m by
    have hvCr : IsValidMultigraph C S_cr := by
      rw [isValidMultigraph_iff]
      exact ⟨hv.generalPosition, fun s hs ↦
        ⟨hv.not_isDiag (Multiset.mem_filter.mp hs).1,
          fun z hz ↦ hv.mem_endpoints (Multiset.mem_filter.mp hs).1 hz⟩⟩
    have hMCr : IsMatching S_cr := by
      rw [isMatching_iff_vertexDegree_le_one] at hM ⊢
      intro x; rw [vertexDegree_eq_card_filter]
      have h1 := Multiset.card_le_card (Multiset.filter_le_filter (fun s ↦ x ∈ s)
        (Multiset.filter_le (fun s ↦ LineCrossSeg (lineThrough p q) s) S))
      have hMx := hM x
      rw [vertexDegree_eq_card_filter] at hMx
      exact h1.trans hMx
    have hrun := (hcr_full S_cr.card S_cr le_rfl hvCr hMCr
      (fun s hs ↦ (Multiset.mem_filter.mp hs).2)).add_right (U := S_nc)
    have hrew : (s(p, q) ::ₘ S_cr) + S_nc = s(p, q) ::ₘ S := by
      rw [Multiset.cons_add, add_comm, ← hS_sp]
    rw [hrew] at hrun
    refine (hrun.mono_pred (fun W hW ↦ ?_)).mono_budget
      (Multiset.card_le_card (Multiset.filter_le _ S))
    rcases hW with ⟨W₀, rfl, hlp₀⟩
    rw [linePotential_eq_zero_iff] at hlp₀ ⊢
    intro r hr
    rcases Multiset.mem_add.mp hr with hr0 | hrnc
    · exact hlp₀ r hr0
    · exact (Multiset.mem_filter.mp hrnc).2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro A hAcard hvA hMA hAlc
    by_cases hcfA : CrossingFree A
    · exact (libLine_clean hconv hp_out hq_out hpq hTTI hgen_pq A hvA hMA hcfA hAlc).mono_budget
        hAcard
    · have hex : ∃ s₁ ∈ A, ∃ s₂ ∈ A, SegCross s₁ s₂ := by
        by_contra hno; push Not at hno; apply hcfA; rw [crossingFree_iff]; exact hno
      obtain ⟨s₁, hs₁, s₂, hs₂, hcr⟩ := hex
      have hne12 : s₁ ≠ s₂ := fun h ↦ not_segCross_self _ (h ▸ hcr)
      have hs₂_er : s₂ ∈ A.erase s₁ := (Multiset.mem_erase_of_ne hne12.symm).mpr hs₂
      set R := (A.erase s₁).erase s₂
      have hA_eq : A = s₁ ::ₘ s₂ ::ₘ R := by
        rw [Multiset.cons_erase hs₂_er, Multiset.cons_erase hs₁]
      have hcard2 : 2 ≤ m := by
        have := congrArg Multiset.card hA_eq
        rw [Multiset.card_cons, Multiset.card_cons] at this; omega
      have horient_seg : ∀ s ∈ A, ∃ a b : Point, s = s(a, b) ∧
          0 < orient p q a ∧ orient p q b < 0 := by
        intro s hs; have hlc := hAlc s hs
        induction s using Sym2.ind with | _ x y =>
        rw [lineCrossSeg_lineThrough_iff hpq] at hlc
        rcases lt_or_gt_of_ne (show orient p q x ≠ 0 from fun h ↦ by
            rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with hx_neg | hx_pos
        · exact ⟨y, x, Sym2.eq_swap, by nlinarith, hx_neg⟩
        · exact ⟨x, y, rfl, hx_pos, by nlinarith⟩
      obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := horient_seg s₁ hs₁
      obtain ⟨a₂, b₂, rfl, ha₂, hb₂⟩ := horient_seg s₂ hs₂
      have hflip : IsFlipOutcome s(a₁, b₁) s(a₂, b₂) s(a₁, a₂) s(b₁, b₂) :=
        (isFlipOutcome_iff ..).mpr ⟨hcr, a₁, b₁, a₂, b₂, rfl, rfl, Or.inl rfl⟩
      have hno_lc_a : ¬ LineCrossSeg (lineThrough p q) s(a₁, a₂) := by
        rw [lineCrossSeg_lineThrough_iff hpq]; nlinarith
      have hno_lc_b : ¬ LineCrossSeg (lineThrough p q) s(b₁, b₂) := by
        rw [lineCrossSeg_lineThrough_iff hpq]; nlinarith
      have hvR : IsValidMultigraph C R := by
        rw [isValidMultigraph_iff]
        exact ⟨hvA.generalPosition, fun s hs ↦
          ⟨hvA.not_isDiag (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs)),
            fun z hz ↦ hvA.mem_endpoints
              (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs)) hz⟩⟩
      have hMR : IsMatching R := by
        rw [isMatching_iff_vertexDegree_le_one] at hMA ⊢
        intro x; have hle := hMA x
        rw [hA_eq, vertexDegree_cons, vertexDegree_cons] at hle; omega
      have hRlc : ∀ s ∈ R, LineCrossSeg (lineThrough p q) s := fun s hs ↦
        hAlc s (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs))
      have hRcard : R.card ≤ m - 2 := by
        have := congrArg Multiset.card hA_eq
        rw [Multiset.card_cons, Multiset.card_cons] at this; omega
      have hStep : s(p, q) ::ₘ A = s(a₁, b₁) ::ₘ s(a₂, b₂) ::ₘ (s(p, q) ::ₘ R) := by
        rw [hA_eq, Multiset.cons_swap s(p, q) s(a₁, b₁), Multiset.cons_swap s(p, q) s(a₂, b₂)]
      refine (ReachableRI.step (flipStep_iff.mpr
        ⟨s(p, q) ::ₘ R, s(a₁, b₁), s(a₂, b₂), s(a₁, a₂), s(b₁, b₂),
          hStep, rfl, hflip⟩) ?_).mono_budget (show (m - 2) + 1 ≤ m by omega)
      have hsub := (ihm (m - 2) (by omega) R hRcard hvR hMR hRlc).add_right
        (U := {s(a₁, a₂), s(b₁, b₂)})
      have hrew : (s(p, q) ::ₘ R) + {s(a₁, a₂), s(b₁, b₂)} =
          s(a₁, a₂) ::ₘ s(b₁, b₂) ::ₘ (s(p, q) ::ₘ R) := by
        rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
      rw [hrew] at hsub
      refine hsub.mono_pred (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, hlp₀⟩
      rw [linePotential_eq_zero_iff] at hlp₀ ⊢
      intro r hr
      rcases Multiset.mem_add.mp hr with hr0 | hr2
      · exact hlp₀ r hr0
      · rcases Multiset.mem_cons.mp hr2 with rfl | hr2'
        · exact hno_lc_a
        · rw [Multiset.mem_singleton.mp hr2']; exact hno_lc_b

/-- If a segment `s(p, q)` separates a finite point set `C` (with `insert p (insert q C)` in affine
general position), then `p ∉ convexHull ℝ C`. -/
private theorem notMem_convexHull_of_segSeparates {C : Finset Point} {p q : Point}
    (hsep : SegSeparates s(p, q) C)
    (hgen : EuclideanSpace.InAffineGeneralPosition
      ((insert p (insert q C) : Finset Point) : Set Point)) :
    p ∉ convexHull ℝ (C : Set Point) := by
  intro hp_in
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj, hunion, hcr⟩ := segSeparates_iff.mp hsep
  have hpC : p ∉ C := by
    intro hp_mem
    have hp_u : p ∈ C₁ ∪ C₂ := hunion.symm ▸ hp_mem
    rcases Finset.mem_union.mp hp_u with hp1 | hp2
    · obtain ⟨y, hy2⟩ := hC₂
      exact not_segCross_of_shared_endpoint (p := p) (by simp) (by simp) (hcr p hp1 y hy2)
    · obtain ⟨x, hx1⟩ := hC₁
      exact not_segCross_of_shared_endpoint (p := p) (by simp) (by simp) (hcr x hx1 p hp2)
  have hgen_pC : EuclideanSpace.InAffineGeneralPosition ((insert p C : Finset Point) : Set Point) :=
    hgen.subset (Finset.coe_subset.mpr (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzC
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzC)))
  obtain ⟨a, b, c, haC, hbC, hcC, _, hpbc, hapc, habp⟩ :=
    exists_triangle_containing_of_mem_convexHull hgen_pC
      (Finset.subset_insert p C) (Finset.mem_insert_self p C) hpC hp_in
  have hcontra : ∀ u v w : Point,
      u ∈ C → v ∈ C → w ∈ C →
      0 < orient p v w → 0 < orient u p w → 0 < orient u v p →
      ((u ∈ C₁ ∧ v ∈ C₁ ∧ w ∈ C₂) ∨ (u ∈ C₂ ∧ v ∈ C₂ ∧ w ∈ C₁)) → False := by
    intro u v w _ _ _ hpvw hupw _ hpart
    have hcr_uw : ProperCross p q u w := by
      rcases hpart with ⟨hu1, _, hw2⟩ | ⟨hu2, _, hw1⟩
      · exact (segCross_mk ..).mp (hcr u hu1 w hw2)
      · exact ((segCross_mk ..).mp (hcr w hw1 u hu2)).swap_right
    have hcr_vw : ProperCross p q v w := by
      rcases hpart with ⟨_, hv1, hw2⟩ | ⟨_, hv2, hw1⟩
      · exact (segCross_mk ..).mp (hcr v hv1 w hw2)
      · exact ((segCross_mk ..).mp (hcr w hw1 v hv2)).swap_right
    have huw_id : orient u w q = -orient p q w + orient p q u - orient u p w := by
      simp only [orient_eq]; ring
    have hvw_id : orient v w q = -orient p q w + orient p q v + orient p v w := by
      simp only [orient_eq]; ring
    have huwp : orient u w p = -orient u p w := by simp only [orient_eq]; ring
    have hvwp : orient v w p = orient p v w := by simp only [orient_eq]; ring
    have h1 := (properCross_iff.mp hcr_uw).1
    have h2 := (properCross_iff.mp hcr_uw).2
    have h3 := (properCross_iff.mp hcr_vw).1
    have h4 := (properCross_iff.mp hcr_vw).2
    rcases lt_or_gt_of_ne (show orient p q w ≠ 0 from fun h ↦ by
        rw [h, mul_zero] at h1; exact lt_irrefl 0 h1) with hw_neg | hw_pos
    · have hv_pos : 0 < orient p q v := by nlinarith
      have hvwq_pos : 0 < orient v w q := by linarith
      nlinarith
    · have hu_neg : orient p q u < 0 := by nlinarith
      have huwq_neg : orient u w q < 0 := by linarith
      nlinarith
  have hsum_zero :
      orient p b c * orient p q a + orient a p c * orient p q b +
        orient a b p * orient p q c = 0 := by
    simp only [orient_eq]; ring
  have hsame : ∀ x ∈ C₁, ∀ y ∈ C₁, 0 < orient p q x * orient p q y := by
    intro x hx y hy
    obtain ⟨z, hz⟩ := hC₂
    have hxz := (properCross_iff.mp ((segCross_mk ..).mp (hcr x hx z hz))).1
    have hyz := (properCross_iff.mp ((segCross_mk ..).mp (hcr y hy z hz))).1
    rcases lt_or_gt_of_ne (show orient p q z ≠ 0 from fun h ↦ by
        rw [h, mul_zero] at hxz; exact lt_irrefl 0 hxz) with hz_neg | hz_pos
    · have hx_pos : 0 < orient p q x := by nlinarith
      have hy_pos : 0 < orient p q y := by nlinarith
      exact mul_pos hx_pos hy_pos
    · have hx_neg : orient p q x < 0 := by nlinarith
      have hy_neg : orient p q y < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg hx_neg hy_neg
  have hsame2 : ∀ x ∈ C₂, ∀ y ∈ C₂, 0 < orient p q x * orient p q y := by
    intro x hx y hy
    obtain ⟨z, hz⟩ := hC₁
    have hxz := (properCross_iff.mp ((segCross_mk ..).mp (hcr z hz x hx))).1
    have hyz := (properCross_iff.mp ((segCross_mk ..).mp (hcr z hz y hy))).1
    rcases lt_or_gt_of_ne (show orient p q z ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hxz; exact lt_irrefl 0 hxz) with hz_neg | hz_pos
    · have hx_pos : 0 < orient p q x := by nlinarith
      have hy_pos : 0 < orient p q y := by nlinarith
      exact mul_pos hx_pos hy_pos
    · have hx_neg : orient p q x < 0 := by nlinarith
      have hy_neg : orient p q y < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg hx_neg hy_neg
  have hnot_all1 : ¬ (a ∈ C₁ ∧ b ∈ C₁ ∧ c ∈ C₁) := by
    rintro ⟨ha1, hb1, hc1⟩
    have hab := hsame a ha1 b hb1
    have hac := hsame a ha1 c hc1
    rcases lt_or_gt_of_ne (show orient p q a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hab; exact lt_irrefl 0 hab) with ha_neg | ha_pos
    · have hb_neg : orient p q b < 0 := by nlinarith
      have hc_neg : orient p q c < 0 := by nlinarith
      nlinarith
    · have hb_pos : 0 < orient p q b := by nlinarith
      have hc_pos : 0 < orient p q c := by nlinarith
      nlinarith
  have hnot_all2 : ¬ (a ∈ C₂ ∧ b ∈ C₂ ∧ c ∈ C₂) := by
    rintro ⟨ha2, hb2, hc2⟩
    have hab := hsame2 a ha2 b hb2
    have hac := hsame2 a ha2 c hc2
    rcases lt_or_gt_of_ne (show orient p q a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hab; exact lt_irrefl 0 hab) with ha_neg | ha_pos
    · have hb_neg : orient p q b < 0 := by nlinarith
      have hc_neg : orient p q c < 0 := by nlinarith
      nlinarith
    · have hb_pos : 0 < orient p q b := by nlinarith
      have hc_pos : 0 < orient p q c := by nlinarith
      nlinarith
  have haU : a ∈ C₁ ∨ a ∈ C₂ := Finset.mem_union.mp (hunion.symm ▸ haC)
  have hbU : b ∈ C₁ ∨ b ∈ C₂ := Finset.mem_union.mp (hunion.symm ▸ hbC)
  have hcU : c ∈ C₁ ∨ c ∈ C₂ := Finset.mem_union.mp (hunion.symm ▸ hcC)
  rcases haU with ha1 | ha2 <;> rcases hbU with hb1 | hb2 <;> rcases hcU with hc1 | hc2
  · exact hnot_all1 ⟨ha1, hb1, hc1⟩
  · exact hcontra a b c haC hbC hcC hpbc hapc habp (Or.inl ⟨ha1, hb1, hc2⟩)
  · exact hcontra c a b hcC haC hbC (by rw [orient_cycle, orient_cycle]; exact habp)
      (by rw [orient_cycle, orient_cycle]; exact hpbc)
      (by rw [orient_cycle, orient_cycle]; exact hapc) (Or.inl ⟨hc1, ha1, hb2⟩)
  · exact hcontra b c a hbC hcC haC (by rw [orient_cycle]; exact hapc)
      (by rw [orient_cycle]; exact habp) (by rw [orient_cycle]; exact hpbc) (Or.inr ⟨hb2, hc2, ha1⟩)
  · exact hcontra b c a hbC hcC haC (by rw [orient_cycle]; exact hapc)
      (by rw [orient_cycle]; exact habp) (by rw [orient_cycle]; exact hpbc) (Or.inl ⟨hb1, hc1, ha2⟩)
  · exact hcontra c a b hcC haC hbC (by rw [orient_cycle, orient_cycle]; exact habp)
      (by rw [orient_cycle, orient_cycle]; exact hpbc)
      (by rw [orient_cycle, orient_cycle]; exact hapc) (Or.inr ⟨hc2, ha2, hb1⟩)
  · exact hcontra a b c haC hbC hcC hpbc hapc habp (Or.inr ⟨ha2, hb2, hc1⟩)
  · exact hnot_all2 ⟨ha2, hb2, hc2⟩

/-- **Lemma 4.2 (`lem:libLine`, `SegSeparates` form)**: Given a matching `S` on convex `C` and a
segment `s(p, q)` separating `C` (with `insert p (insert q C)` in general position), at most
`S.card` removal-and-insertion flips on `s(p, q) ::ₘ S` liberate `lineThrough p q`. -/
theorem lem_libLine_of_segSeparates {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {p q : Point} (hsep : SegSeparates s(p, q) C)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph C S)
    (hgen_pq : EuclideanSpace.InAffineGeneralPosition
      ((insert p (insert q C) : Finset Point) : Set Point))
    (hM : IsMatching S) :
    ReachableRI (fun W ↦ linePotential (lineThrough p q) W = 0)
      (s(p, q) ::ₘ S) S.card := by
  have hp_out : p ∉ convexHull ℝ (C : Set Point) :=
    notMem_convexHull_of_segSeparates hsep hgen_pq
  have hsep_qp : SegSeparates s(q, p) C := by
    rwa [Sym2.eq_swap]
  have hgen_qp : EuclideanSpace.InAffineGeneralPosition
      ((insert q (insert p C) : Finset Point) : Set Point) :=
    hgen_pq.subset (Finset.coe_subset.mpr (by
      intro z hz; simp only [Finset.mem_insert] at hz ⊢; tauto))
  have hq_out : q ∉ convexHull ℝ (C : Set Point) :=
    notMem_convexHull_of_segSeparates hsep_qp hgen_qp
  obtain ⟨C₁, C₂, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, _, hunion, hcr⟩ := segSeparates_iff.mp hsep
  have hcr12 : SegCross s(p, q) s(p₁, p₂) := hcr p₁ hp₁ p₂ hp₂
  have hpq : p ≠ q := Sym2.mk_isDiag_iff.not.mp hcr12.not_isDiag_left
  obtain ⟨t, u, ht0, ht1, hu0, hu1, htu⟩ :=
    ProperCross.exists_inter_params ((segCross_mk ..).mp hcr12)
  have hTTI : (openSegment ℝ p q ∩ convexHull ℝ (C : Set Point)).Nonempty := by
    refine ⟨(1 - t) • p + t • q, ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
    have hp₁C : p₁ ∈ C := hunion ▸ Finset.mem_union_left C₂ hp₁
    have hp₂C : p₂ ∈ C := hunion ▸ Finset.mem_union_right C₁ hp₂
    rw [htu]
    exact (convex_convexHull ℝ (C : Set Point))
      (subset_convexHull ℝ (C : Set Point) (Finset.mem_coe.mpr hp₁C))
      (subset_convexHull ℝ (C : Set Point) (Finset.mem_coe.mpr hp₂C))
      (by linarith) hu0.le (by ring)
  exact lem_libLine hconv hp_out hq_out hpq hTTI hv hgen_pq hM

end Papers.arxiv_2307_00853
