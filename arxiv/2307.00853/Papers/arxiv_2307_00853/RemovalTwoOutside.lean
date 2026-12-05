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

public import Papers.arxiv_2307_00853.RemovalTwoOutsideHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Removal Choice with Two Points Outside a Convex (Section 3.3, Theorem 3.4)

This module completes Section 3.3 of da Fonseca–Gerard–Rivier (`arXiv:2307.00853`):

* `thm_2OutsideR_TTO`: complete `O(2^t · d_conv(n))` removal-choice untangling in the `TTO` case
  `Disjoint (openSegment ℝ q q') (convexHull ℝ C)` using extreme separation, closest `q'`-crossing
  flips, and the Quadrant Barrier for `stepA_farthest_outside`.
* **Theorem 3.4 (`thm_2OutsideR`, `thm:2OutsideR`)**: for `P = C ∪ T` with `C` in convex position,
  all points of `T` outside `convexHull ℝ C`, and `T.card ≤ 2`, any valid multigraph `S` on `P`
  with `S.card ≤ n` can be untangled in at most `14 * 2 ^ (degSum T S) * d n` removal-choice flips.

## Main results

* `Papers.arxiv_2307_00853.thm_2OutsideR_TTO`
* `Papers.arxiv_2307_00853.thm_2OutsideR` (Theorem 3.4 / `thm:2OutsideR`)
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### Budget Arithmetic and Single-Point Removal Helper -/

private def fTTO (d : ℕ → ℕ) (n w : ℕ) : ℕ :=
  if w = 0 then d n else (14 * 2 ^ w - 24) * d n

private theorem fTTI_mono' (d : ℕ → ℕ) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    fTTO d n a ≤ fTTO d n b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; exact le_rfl
    · simp only [fTTO, ↓reduceIte, hb]
      have hpow : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc d n = 1 * d n := (one_mul _).symm
        _ ≤ (14 * 2 ^ b - 24) * d n := Nat.mul_le_mul_right _ (by omega)
  · have hb : b ≠ 0 := by omega
    simp only [fTTO, ha, hb, ↓reduceIte]
    exact Nat.mul_le_mul_right _ (by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hab; omega)

private theorem fTTI_le' (d : ℕ → ℕ) (n t : ℕ) : fTTO d n t ≤ 14 * 2 ^ t * d n := by
  by_cases ht : t = 0
  · subst ht; simp only [fTTO, ↓reduceIte, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  · simp only [fTTO, ht, ↓reduceIte]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

private theorem nat_le_two_pow_pred' (t : ℕ) (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      have h := ih (by omega)
      simp only [Nat.add_sub_cancel, pow_succ] at h ⊢; omega

private theorem fTTI_one_pt_le {d : ℕ → ℕ} {n w : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n)
    (hw1 : 1 ≤ w) :
    d n + w * n ≤ fTTO d n w := by
  have hn3 : n ≤ 3 * d n := by omega
  have hw0 : w ≠ 0 := by omega
  simp only [fTTO, hw0, ↓reduceIte]
  have hwp : w ≤ 2 ^ (w - 1) := nat_le_two_pow_pred' w hw1
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hpw1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ _ (by norm_num)
  by_cases hw_eq1 : w = 1
  · subst hw_eq1; simp only [one_mul, pow_one]; omega
  · have hpw2 : 2 ≤ 2 ^ (w - 1) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ w - 1)
    have hwn : w * n ≤ 3 * 2 ^ (w - 1) * d n := by
      calc w * n ≤ 2 ^ (w - 1) * (3 * d n) := Nat.mul_le_mul hwp hn3
        _ = 3 * 2 ^ (w - 1) * d n := by ring
    have hcoef : 1 + 3 * 2 ^ (w - 1) ≤ 14 * 2 ^ w - 24 := by omega
    calc d n + w * n ≤ d n + 3 * 2 ^ (w - 1) * d n := Nat.add_le_add_left hwn _
      _ = (1 + 3 * 2 ^ (w - 1)) * d n := by ring
      _ ≤ (14 * 2 ^ w - 24) * d n := Nat.mul_le_mul_right _ hcoef

private theorem pow_two_add_le' {a b w : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ w) :
    2 ^ a + 2 ^ b ≤ 2 + 2 ^ (w - 1) := by
  have ha2 : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) ha
  have hb2 : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have hpow_le : 2 ^ (a + b) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hab
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hprod : 2 * (2 ^ a + 2 ^ b) ≤ 2 ^ (a + b) + 4 := by
    rw [pow_add]; zify at ha2 hb2 ⊢; nlinarith
  omega

private theorem fTTI_split_le' {d : ℕ → ℕ} {n w a b : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n)
    (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ w) :
    fTTO d n (w - 1) + n + 1 + fTTO d n a + fTTO d n b ≤ fTTO d n w := by
  have hw1 : w - 1 ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  simp only [fTTO, hw1, ha0, hb0, hw0, ↓reduceIte]
  have hsum := pow_two_add_le' ha hb hab
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hpa : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) ha
  have hpb : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have hpw1 : 2 ≤ 2 ^ (w - 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ w - 1)
  have hpw : 4 ≤ 2 ^ w := by omega
  have hn4 : n + 1 ≤ 4 * d n := by omega
  have hcoef : (14 * 2 ^ (w - 1) - 24) + (14 * 2 ^ a - 24) + (14 * 2 ^ b - 24) + 4 ≤
      14 * 2 ^ w - 24 := by omega
  calc (14 * 2 ^ (w - 1) - 24) * d n + n + 1 + (14 * 2 ^ a - 24) * d n +
        (14 * 2 ^ b - 24) * d n
      ≤ (14 * 2 ^ (w - 1) - 24) * d n + 4 * d n + (14 * 2 ^ a - 24) * d n +
        (14 * 2 ^ b - 24) * d n := by omega
    _ = ((14 * 2 ^ (w - 1) - 24) + (14 * 2 ^ a - 24) + (14 * 2 ^ b - 24) + 4) * d n := by ring
    _ ≤ (14 * 2 ^ w - 24) * d n := Nat.mul_le_mul_right _ hcoef

private theorem fTTI_two_prev_le' {d : ℕ → ℕ} {n w : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n)
    (hw : 2 ≤ w) :
    fTTO d n (w - 1) + n + 1 + fTTO d n (w - 1) + n ≤ fTTO d n w := by
  have hw1 : w - 1 ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  simp only [fTTO, hw1, hw0, ↓reduceIte]
  have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => omega | succ k => simp [pow_succ, mul_comm]
  have hpw1 : 2 ≤ 2 ^ (w - 1) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ w - 1)
  have hpw : 4 ≤ 2 ^ w := by omega
  have h2n : 2 * n + 1 ≤ 7 * d n := by omega
  have hcoef : 2 * (14 * 2 ^ (w - 1) - 24) + 7 ≤ 14 * 2 ^ w - 24 := by omega
  calc (14 * 2 ^ (w - 1) - 24) * d n + n + 1 + (14 * 2 ^ (w - 1) - 24) * d n + n
      ≤ 2 * ((14 * 2 ^ (w - 1) - 24) * d n) + 7 * d n := by omega
    _ = (2 * (14 * 2 ^ (w - 1) - 24) + 7) * d n := by ring
    _ ≤ (14 * 2 ^ w - 24) * d n := Nat.mul_le_mul_right _ hcoef

/-- Untangle an arbitrary valid multigraph on `C ∪ {q}` (`C` convex) in at most
`d n + vertexDegree S q * n` removal-choice flips: first untangle `CC` via `hd.untangleR`, then
apply `thm_1InsideOutsideR`. -/
private theorem untangleR_one_point {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q : Point} {P : Finset Point}
    (hP : P = C ∪ {q}) {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S) {n : ℕ} (hcard : S.card ≤ n) :
    UntangleR S (d n + vertexDegree S q * n) := by
  classical
  let S_CC := S.filter (fun s ↦ q ∉ s)
  let S_q := S.filter (fun s ↦ q ∈ s)
  have hS_sp : S = S_CC + S_q :=
    (Multiset.filter_add_not (fun s ↦ q ∉ s) S).symm.trans (by
      congr 1; exact Multiset.filter_congr (fun _ _ ↦ not_not))
  have hP_ins : P = insert q C := by rw [hP, Finset.union_comm, Finset.singleton_union]
  have hvCC : IsValidMultigraph C S_CC := by
    rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by rw [hP_ins]; simp)), fun s hs ↦ ?_⟩
    have hsS := (Multiset.mem_filter.mp hs).1
    have hnq := (Multiset.mem_filter.mp hs).2
    refine ⟨hv.not_isDiag hsS, fun x hx ↦ ?_⟩
    have hxP : x ∈ insert q C := hP_ins ▸ hv.mem_endpoints hsS hx
    rcases Finset.mem_insert.mp hxP with rfl | hxC
    · exact absurd hx hnq
    · exact hxC
  have hCC_card : S_CC.card ≤ n :=
    (Multiset.card_le_card (Multiset.filter_le _ S)).trans hcard
  have hstep1 := (((hd.untangleR hconv hvCC hCC_card).and_valid hvCC).and_card_and_degSum
    {q}).add_right (U := S_q)
  rw [← hS_sp] at hstep1
  refine hstep1.trans (fun W hW ↦ ?_)
  rcases hW with ⟨W_CC, rfl, ⟨⟨hcfW, hvW_CC⟩, hcardW, hdegW⟩⟩
  have hvW : IsValidMultigraph P (W_CC + S_q) := by
    rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with h1 | h2
    · exact ⟨hvW_CC.not_isDiag h1, fun x hx ↦ by
        rw [hP_ins]; exact Finset.mem_insert_of_mem (hvW_CC.mem_endpoints h1 hx)⟩
    · exact ⟨hv.not_isDiag (Multiset.mem_filter.mp h2).1, fun x hx ↦
        hv.mem_endpoints (Multiset.mem_filter.mp h2).1 hx⟩
  have hq_not_WCC : ∀ s ∈ W_CC, q ∉ s := by
    intro s hs hqs
    have hdeg_pos : 1 ≤ vertexDegree W_CC q := by
      rw [vertexDegree_eq_card_filter]
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hqs⟩⟩
    have hdeg0 : degSum {q} S_CC = 0 := by
      rw [degSum_eq_sum, Finset.sum_singleton, vertexDegree_eq_card_filter]
      have : S_CC.filter (fun s ↦ q ∈ s) = 0 := by
        rw [Multiset.filter_eq_nil]; intro r hr; exact (Multiset.mem_filter.mp hr).2
      rw [this, Multiset.card_zero]
    rw [degSum_eq_sum, Finset.sum_singleton] at hdegW
    omega
  have hfilt_eq : (W_CC + S_q).filter (fun s ↦ q ∉ s) = W_CC := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hq_not_WCC]
    have h0 : S_q.filter (fun s ↦ q ∉ s) = 0 := by
      rw [Multiset.filter_eq_nil]; intro r hr hnr; exact hnr (Multiset.mem_filter.mp hr).2
    rw [h0, add_zero]
  have hcf_filt : CrossingFree ((W_CC + S_q).filter (fun s ↦ q ∉ s)) := by rwa [hfilt_eq]
  have htseg : tSegCount {q} (W_CC + S_q) = vertexDegree S q := by
    rw [tSegCount_singleton, vertexDegree_eq_card_filter, Multiset.filter_add]
    have h0 : W_CC.filter (fun s ↦ q ∈ s) = 0 := by
      rw [Multiset.filter_eq_nil]; exact hq_not_WCC
    have h1 : S_q.filter (fun s ↦ q ∈ s) = S_q :=
      Multiset.filter_eq_self.mpr (fun _ hr ↦ (Multiset.mem_filter.mp hr).2)
    rw [h0, h1, zero_add, vertexDegree_eq_card_filter]
  have hW_card : (W_CC + S_q).card ≤ n := by
    rw [Multiset.card_add, hcardW, ← Multiset.card_add, ← hS_sp]; exact hcard
  have hres := thm_1InsideOutsideR hconv hP hvW hcf_filt
  rw [htseg] at hres
  exact hres.mono_budget (Nat.mul_le_mul_left _ hW_card)

private theorem degSum_pair_eq' {q q' : Point} (hqq' : q ≠ q') (S : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) S = vertexDegree S q + vertexDegree S q' := by
  rw [degSum_eq_sum, Finset.sum_pair hqq']

private theorem degSum_pair_cons_CT' {C : Finset Point} {q q' q_a p : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hqq' : q ≠ q') (hqa : q_a = q ∨ q_a = q') (hpC : p ∈ C) (R : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) (s(q_a, p) ::ₘ R) =
      1 + degSum ({q, q'} : Finset Point) R := by
  classical
  have hpq : p ≠ q := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
  have hpq' : p ≠ q' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
  rw [degSum_pair_eq' hqq', degSum_pair_eq' hqq', vertexDegree_cons, vertexDegree_cons]
  rcases hqa with rfl | rfl
  · simp [Sym2.mem_iff, hqq'.symm, hpq'.symm]; omega
  · simp [Sym2.mem_iff, hqq', hpq.symm]; omega

private theorem degSum_pair_cons_TT' {q q' : Point} (hqq' : q ≠ q')
    (R : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) (s(q, q') ::ₘ R) =
      2 + degSum ({q, q'} : Finset Point) R := by
  classical
  rw [degSum_pair_eq' hqq', degSum_pair_eq' hqq', vertexDegree_cons, vertexDegree_cons]
  simp [Sym2.mem_iff]; omega

private theorem degSum_pair_cons_CC' {C : Finset Point} {q q' a b : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hqq' : q ≠ q') (haC : a ∈ C) (hbC : b ∈ C) (R : Multiset (Sym2 Point)) :
    degSum ({q, q'} : Finset Point) (s(a, b) ::ₘ R) = degSum ({q, q'} : Finset Point) R := by
  classical
  have haq : a ≠ q := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
  have hbq : b ≠ q := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC))
  have haq' : a ≠ q' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
  have hbq' : b ≠ q' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC))
  rw [degSum_pair_eq' hqq', degSum_pair_eq' hqq', vertexDegree_cons, vertexDegree_cons]
  simp [Sym2.mem_iff, haq.symm, hbq.symm, haq'.symm, hbq'.symm]

/-! ### Phase 3 of `thm_2OutsideR_TTO`: Closest-Crossing Flip + Quadrant Barrier -/

/-- Phase 3 of the `TTO` case: given `s(q, p') ::ₘ (S_CC + S_T)` with `S_CC + S_T` crossing-free,
no `s(q, q')`, `v` separating `q'` from `insert q C`, and globally farthest crossing
`s(q', r_far) ∈ S_T` along `s(q, p')`, untangles in at most `fTTI d n w - fTTI d n (w - 1) - n`
flips using the strong induction hypothesis `ih`. -/
private theorem tto_phase3_step {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' p' r_far v_sep : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTO : Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point)))
    (hsep : ∀ x ∈ insert q C, inner ℝ v_sep x < inner ℝ v_sep q')
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    {d : ℕ → ℕ} {n w : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n) (hw2 : 2 ≤ w)
    (hp'C : p' ∈ C) (hrfC : r_far ∈ C)
    {S_CC S_T : Multiset (Sym2 Point)}
    (hvCC : IsValidMultigraph C S_CC) (hvT : IsValidMultigraph P S_T)
    (hT_inc : ∀ s ∈ S_T, q ∈ s ∨ q' ∈ s) (hnoTT : s(q, q') ∉ S_T)
    (hcf : CrossingFree (S_CC + S_T))
    (hcard_lt : (S_CC + S_T).card + 1 ≤ n)
    (hdeg_le : degSum ({q, q'} : Finset Point) (S_CC + S_T) ≤ w - 1)
    (hrf_mem : s(q', r_far) ∈ S_T)
    {t_far u_far : ℝ} (htf0 : 0 < t_far) (htf1 : t_far < 1)
    (huf0 : 0 < u_far) (huf1 : u_far < 1)
    (hxfar_eq : (1 - t_far) • q + t_far • p' = (1 - u_far) • q' + u_far • r_far)
    (hcr_far : SegCross s(q, p') s(q', r_far))
    (hmax_all : ∀ s ∈ S_CC + S_T, ∀ a b : Point, s = s(a, b) →
      ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
        (1 - t) • q + t • p' = (1 - u) • a + u • b → t ≤ t_far)
    (ih : ∀ m < w, ∀ M : Multiset (Sym2 Point), M.card ≤ n → IsValidMultigraph P M →
      degSum ({q, q'} : Finset Point) M ≤ m → UntangleR M (fTTO d n m)) :
    UntangleR (s(q, p') ::ₘ (S_CC + S_T)) (fTTO d n w - fTTO d n (w - 1) - n) := by
  classical
  set remBudget := fTTO d n w - fTTO d n (w - 1) - n
  have hrem_ge1 : 1 ≤ remBudget := by
    have h2 := fTTI_two_prev_le' hn2 hdn hw2; omega
  set remBudget1 := remBudget - 1
  have hrem_eq : remBudget = remBudget1 + 1 := by omega
  have hq_ne_p' : q ≠ p' := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
  have hqP : q ∈ (P : Set Point) := by rw [hP]; simp
  have hq'P : q' ∈ (P : Set Point) := by rw [hP]; simp
  have hp'P : p' ∈ (P : Set Point) := by
    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'C)
  -- Helper: every `s ∈ S_T` is either `s(q, x)` or `s(q', x)` with `x ∈ C`.
  have hST_class : ∀ s ∈ S_T, (∃ x ∈ C, s = s(q, x)) ∨ (∃ x ∈ C, s = s(q', x)) := by
    intro s hs
    induction s using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvT.not_isDiag hs)
    have haP : a ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hs (by simp)
    have hbP : b ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hs (by simp)
    have hmemC : ∀ u v : Point, s(u, v) ∈ S_T → u ≠ v → u = q ∨ u = q' → v ∈ C := by
      intro u v huv hne hu
      have hvP : v ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints huv (by simp)
      rcases Finset.mem_insert.mp hvP with rfl | hv'
      · rcases hu with rfl | rfl
        · exact absurd rfl hne
        · rw [Sym2.eq_swap] at huv; exact absurd huv hnoTT
      · rcases Finset.mem_insert.mp hv' with rfl | hvC
        · rcases hu with rfl | rfl
          · exact absurd huv hnoTT
          · exact absurd rfl hne
        · exact hvC
    rcases hT_inc s(a, b) hs with hqab | hq'ab
    · simp only [Sym2.mem_iff] at hqab
      rcases hqab with rfl | rfl
      · exact Or.inl ⟨b, hmemC q b hs hab (Or.inl rfl), rfl⟩
      · rw [Sym2.eq_swap] at hs
        exact Or.inl ⟨a, hmemC q a hs hab.symm (Or.inl rfl), Sym2.eq_swap⟩
    · simp only [Sym2.mem_iff] at hq'ab
      rcases hq'ab with rfl | rfl
      · exact Or.inr ⟨b, hmemC q' b hs hab (Or.inr rfl), rfl⟩
      · rw [Sym2.eq_swap] at hs
        exact Or.inr ⟨a, hmemC q' a hs hab.symm (Or.inr rfl), Sym2.eq_swap⟩
  -- Pick `r₁ ∈ C` with `s(q', r₁) ∈ S_T` crossing `s(q, p')` at the MINIMUM parameter `t₁` along
  -- `q → p'`!
  let crossQ' : Finset Point := C.filter (fun r ↦ s(q', r) ∈ S_T ∧ SegCross s(q, p') s(q', r))
  have hcrossQ'_ne : crossQ'.Nonempty := ⟨r_far, Finset.mem_filter.mpr ⟨hrfC, hrf_mem, hcr_far⟩⟩
  let tParamQ' : Point → ℝ := fun r ↦
    if h : SegCross s(q, p') s(q', r) then
      ((segCross_mk ..).mp h).exists_inter_params.choose
    else 0
  have htParamQ'_spec : ∀ r, (h : SegCross s(q, p') s(q', r)) →
      ∃ u : ℝ, 0 < tParamQ' r ∧ tParamQ' r < 1 ∧ 0 < u ∧ u < 1 ∧
        (1 - tParamQ' r) • q + tParamQ' r • p' = (1 - u) • q' + u • r := by
    intro r h; dsimp only [tParamQ']; split_ifs
    exact ((segCross_mk ..).mp h).exists_inter_params.choose_spec
  obtain ⟨r₁, hr₁_mem_cf, hr₁_min⟩ := crossQ'.exists_min_image tParamQ' hcrossQ'_ne
  have hr₁C : r₁ ∈ C := (Finset.mem_filter.mp hr₁_mem_cf).1
  have hr₁_ST : s(q', r₁) ∈ S_T := (Finset.mem_filter.mp hr₁_mem_cf).2.1
  have hcr_r₁ : SegCross s(q, p') s(q', r₁) := (Finset.mem_filter.mp hr₁_mem_cf).2.2
  obtain ⟨u₁, ht₁0, ht₁1, hu₁0, hu₁1, hx₁_eq⟩ := htParamQ'_spec r₁ hcr_r₁
  set t₁ := tParamQ' r₁
  have hq'_ne_r₁ : q' ≠ r₁ := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hr₁C))
  have hq_ne_r₁ : q ≠ r₁ := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hr₁C))
  have hq'_ne_p' : q' ≠ p' := fun h ↦ by
    subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp'C))
  have hp'_ne_r₁ : p' ≠ r₁ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := p') (by simp) (by simp) hcr_r₁
  -- Set up the 1-flip of `s(q, p')` with `s(q', r₁)`!
  set R_T := S_T.erase s(q', r₁)
  have hST_eq : S_T = s(q', r₁) ::ₘ R_T := (Multiset.cons_erase hr₁_ST).symm
  have hStep_eq : s(q, p') ::ₘ (S_CC + S_T) =
      s(q, p') ::ₘ s(q', r₁) ::ₘ (S_CC + R_T) := by
    rw [hST_eq, Multiset.add_cons]
  have hvAll : IsValidMultigraph P (S_CC + S_T) := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with h1 | h2
    · exact ⟨hvCC.not_isDiag h1, fun x hx ↦ by
        rw [hP]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hvCC.mem_endpoints h1 hx))⟩
    · exact ⟨hvT.not_isDiag h2, fun x hx ↦ hvT.mem_endpoints h2 hx⟩
  have hvRT : IsValidMultigraph P R_T := by
    rw [isValidMultigraph_iff]
    exact ⟨hgen, fun s hs ↦ ⟨hvT.not_isDiag (Multiset.mem_of_mem_erase hs),
      fun x hx ↦ hvT.mem_endpoints (Multiset.mem_of_mem_erase hs) hx⟩⟩
  have hvRem : IsValidMultigraph P (S_CC + R_T) := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with h1 | h2
    · exact ⟨hvCC.not_isDiag h1, fun x hx ↦ by
        rw [hP]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hvCC.mem_endpoints h1 hx))⟩
    · exact ⟨hvRT.not_isDiag h2, fun x hx ↦ hvRT.mem_endpoints h2 hx⟩
  have hdeg_Rem : degSum ({q, q'} : Finset Point) (S_CC + R_T) ≤ w - 2 := by
    have h1 := degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inr rfl) hr₁C (S_CC + R_T)
    have h2 : S_CC + S_T = s(q', r₁) ::ₘ (S_CC + R_T) := by rw [hST_eq, Multiset.add_cons]
    rw [← h2] at h1; omega
  have hcard_Rem : (S_CC + R_T).card + 2 ≤ n := by
    have h2 : S_CC + S_T = s(q', r₁) ::ₘ (S_CC + R_T) := by rw [hST_eq, Multiset.add_cons]
    have := congrArg Multiset.card h2; rw [Multiset.card_cons] at this; omega
  rw [hrem_eq]
  refine ReachableR.step hStep_eq hcr_r₁ (fun t₁_out t₂_out hf ↦ ?_)
  rcases isFlipOutcome_pair_eq hf with hout1 | hout2
  · -- Outcome 1: `{s(q, q'), s(p', r₁)}` → drop uncrossable `s(q, q')` → `ih (w - 2)`!
    have hpair1 : (t₁_out ::ₘ t₂_out ::ₘ 0 : Multiset (Sym2 Point)) =
        s(q, q') ::ₘ s(p', r₁) ::ₘ 0 := hout1
    have hrew : t₁_out ::ₘ t₂_out ::ₘ (S_CC + R_T) =
        s(q, q') ::ₘ (s(p', r₁) ::ₘ (S_CC + R_T)) := by
      have h1 : t₁_out ::ₘ t₂_out ::ₘ (S_CC + R_T) =
          (t₁_out ::ₘ t₂_out ::ₘ 0) + (S_CC + R_T) := by
        rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
      rw [h1, hpair1, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
    rw [hrew]
    have hv_pr : IsValidMultigraph P (s(p', r₁) ::ₘ (S_CC + R_T)) := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr hp'_ne_r₁, fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;>
          (rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ‹_›))
      · exact ⟨hvRem.not_isDiag hs', fun x hx ↦ hvRem.mem_endpoints hs' hx⟩
    have hdeg_pr : degSum ({q, q'} : Finset Point) (s(p', r₁) ::ₘ (S_CC + R_T)) ≤ w - 2 := by
      rw [degSum_pair_cons_CC' hq_out hq'_out hqq' hp'C hr₁C]; exact hdeg_Rem
    have hcard_pr : (s(p', r₁) ::ₘ (S_CC + R_T)).card ≤ n := by
      rw [Multiset.card_cons]; omega
    have hsub := ih (w - 2) (by omega) (s(p', r₁) ::ₘ (S_CC + R_T)) hcard_pr hv_pr hdeg_pr
    have hunc := isUncrossable_TT_of_TTO hP hTTO
    refine (untangleR_cons_of_uncrossable hv_pr hunc hsub).mono_budget ?_
    have hle1 : fTTO d n (w - 2) ≤ fTTO d n (w - 1) := fTTI_mono' d n (by omega)
    have hle2 := fTTI_two_prev_le' hn2 hdn hw2
    omega
  · -- Outcome 2: `{s(q, r₁), s(q', p')}`!
    have hpair2 : (t₁_out ::ₘ t₂_out ::ₘ 0 : Multiset (Sym2 Point)) =
        s(q, r₁) ::ₘ s(q', p') ::ₘ 0 := by
      rw [Sym2.eq_swap (a := p') (b := q')] at hout2; exact hout2
    -- Branch on whether `lineThrough q' r₁` crosses ZERO segments of `S_CC + S_T`!
    by_cases hlp0 : linePotential (lineThrough q' r₁) (S_CC + S_T) = 0
    · -- Subcase 3a: `lineThrough q' r₁` is a `T`-splitter of `t₁_out ::ₘ t₂_out ::ₘ (S_CC + R_T)`!
      obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hq'_ne_r₁).exists_normal
      have hlc_qp : LineCrossSeg (lineThrough q' r₁) s(q, p') :=
        (lineCrossSeg_lineThrough_iff hq'_ne_r₁ q p').mpr ((segCross_mk ..).mp hcr_r₁).right_lt
      have hsep_qp : (inner ℝ v₀ q - c₀) * (inner ℝ v₀ p' - c₀) < 0 :=
        (lineCrossSeg_iff_of_normal hnorm₀ q p').mp hlc_qp
      set eps : ℝ := if inner ℝ v₀ q < c₀ then 1 else -1
      have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
      set v : Point := eps • v₀
      set c : ℝ := eps * c₀
      have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
      have hnorm : ∀ x : Point, x ∈ lineThrough q' r₁ ↔ inner ℝ v x = c := fun x ↦ by
        dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
      have hq_lt : inner ℝ v q < c := by
        dsimp only [v, c, eps]; rw [real_inner_smul_left]
        split_ifs with h
        · linarith
        · have hne : inner ℝ v₀ q ≠ c₀ := fun heq ↦ by
            rw [heq, sub_self, zero_mul] at hsep_qp; exact lt_irrefl 0 hsep_qp
          have : c₀ < inner ℝ v₀ q := lt_of_le_of_ne (not_lt.mp h) hne.symm
          linarith
      have hp'_gt : c < inner ℝ v p' := by
        have hmul : (inner ℝ v q - c) * (inner ℝ v p' - c) < 0 :=
          (lineCrossSeg_iff_of_normal hnorm q p').mp hlc_qp
        nlinarith
      have hq'_eq : inner ℝ v q' = c :=
        (hnorm q').mp ((mem_lineThrough_iff_orient_eq_zero hq'_ne_r₁).mpr (orient_self_left _ _))
      have hr₁_eq : inner ℝ v r₁ = c :=
        (hnorm r₁).mp ((mem_lineThrough_iff_orient_eq_zero hq'_ne_r₁).mpr (orient_self_right _ _))
      set Rem := S_CC + R_T
      let R₁ := Rem.filter (fun s ↦ ∀ x ∈ s, inner ℝ v x ≤ c)
      let R₂ := Rem.filter (fun s ↦ ¬ ∀ x ∈ s, inner ℝ v x ≤ c)
      have hRem_sp : Rem = R₁ + R₂ := (Multiset.filter_add_not _ Rem).symm
      let P₁ := P.filter (fun x ↦ inner ℝ v x ≤ c)
      let P₂ := P.filter (fun x ↦ c ≤ inner ℝ v x)
      have hind : IndepSubsets P₁ P₂ :=
        indepSubsets_of_line hv_ne c (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      have hR₂_ge : ∀ s ∈ R₂, ∀ x ∈ s, c ≤ inner ℝ v x := by
        intro s hs x hx
        have hsRem := (Multiset.mem_filter.mp hs).1
        have hnotle := (Multiset.mem_filter.mp hs).2
        push Not at hnotle
        obtain ⟨y, hys, hygt⟩ := hnotle
        have hsAll : s ∈ S_CC + S_T := by
          dsimp only [Rem] at hsRem
          rw [hST_eq, Multiset.add_cons]; exact Multiset.mem_cons_of_mem hsRem
        induction s using Sym2.ind with | _ a b =>
        have hno_lc := (linePotential_eq_zero_iff ..).mp hlp0 s(a, b) hsAll
        have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
          by_contra hlt; push Not at hlt
          exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
        simp only [Sym2.mem_iff] at hys hx
        rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
      have hv1_P₁ : IsValidMultigraph P₁ (s(q, r₁) ::ₘ R₁) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hq_ne_r₁, fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hqP, hq_lt.le⟩
          · exact Finset.mem_filter.mpr
              ⟨by rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr₁C),
                hr₁_eq.le⟩
        · exact ⟨hvRem.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
            Finset.mem_filter.mpr ⟨hvRem.mem_endpoints (Multiset.mem_filter.mp hs').1 hz,
              (Multiset.mem_filter.mp hs').2 z hz⟩⟩
      have hv2_P₂ : IsValidMultigraph P₂ (s(q', p') ::ₘ R₂) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hq'_ne_p', fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hq'P, hq'_eq.ge⟩
          · exact Finset.mem_filter.mpr ⟨hp'P, hp'_gt.le⟩
        · exact ⟨hvRem.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
            Finset.mem_filter.mpr ⟨hvRem.mem_endpoints (Multiset.mem_filter.mp hs').1 hz,
              hR₂_ge s hs' z hz⟩⟩
      have hv1_P : IsValidMultigraph P (s(q, r₁) ::ₘ R₁) := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun s hs ↦ ⟨hv1_P₁.not_isDiag hs, fun z hz ↦
          Finset.filter_subset _ P (hv1_P₁.mem_endpoints hs hz)⟩⟩
      have hv2_P : IsValidMultigraph P (s(q', p') ::ₘ R₂) := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun s hs ↦ ⟨hv2_P₂.not_isDiag hs, fun z hz ↦
          Finset.filter_subset _ P (hv2_P₂.mem_endpoints hs hz)⟩⟩
      set w₁ := degSum ({q, q'} : Finset Point) (s(q, r₁) ::ₘ R₁)
      set w₂ := degSum ({q, q'} : Finset Point) (s(q', p') ::ₘ R₂)
      have hw₁_ge1 : 1 ≤ w₁ := by
        dsimp only [w₁]; rw [degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inl rfl) hr₁C R₁]; omega
      have hw₂_ge1 : 1 ≤ w₂ := by
        dsimp only [w₂]; rw [degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inr rfl) hp'C R₂]; omega
      have hw₁₂_sum : w₁ + w₂ ≤ w := by
        dsimp only [w₁, w₂]
        rw [degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inl rfl) hr₁C R₁,
          degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inr rfl) hp'C R₂]
        have hsum : degSum ({q, q'} : Finset Point) R₁ + degSum ({q, q'} : Finset Point) R₂ =
            degSum ({q, q'} : Finset Point) Rem := by rw [← degSum_add, ← hRem_sp]
        omega
      have h1_card : (s(q, r₁) ::ₘ R₁).card ≤ n := by
        have : R₁.card ≤ Rem.card := Multiset.card_le_card (Multiset.filter_le _ Rem)
        rw [Multiset.card_cons]; omega
      have h2_card : (s(q', p') ::ₘ R₂).card ≤ n := by
        have : R₂.card ≤ Rem.card := Multiset.card_le_card (Multiset.filter_le _ Rem)
        rw [Multiset.card_cons]; omega
      have hu1 := ih w₁ (by omega) (s(q, r₁) ::ₘ R₁) h1_card hv1_P le_rfl
      have hu2 := ih w₂ (by omega) (s(q', p') ::ₘ R₂) h2_card hv2_P le_rfl
      have hcomb := untangleR_add_of_indep hind hv1_P₁ hv2_P₂ hu1 hu2
      have hrew_out2 : t₁_out ::ₘ t₂_out ::ₘ Rem =
          (s(q, r₁) ::ₘ R₁) + (s(q', p') ::ₘ R₂) := by
        have h1 : t₁_out ::ₘ t₂_out ::ₘ Rem = (t₁_out ::ₘ t₂_out ::ₘ 0) + Rem := by
          rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
        rw [h1, hpair2, hRem_sp, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
          Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
      rw [hrew_out2]
      refine hcomb.mono_budget ?_
      have hsp := fTTI_split_le' hn2 hdn hw2 hw₁_ge1 hw₂_ge1 hw₁₂_sum
      omega
    · -- Subcase 3b: `linePotential (lineThrough q' r₁) (S_CC + S_T) ≠ 0`!
      -- Step 1: Prove `s(q, r₁)` is `CTO`!
      have hqr₁_CTO : Disjoint (openSegment ℝ q r₁) (convexHull ℝ (C : Set Point)) := by
        by_cases hr₁_CTO : Disjoint (openSegment ℝ q' r₁) (convexHull ℝ (C : Set Point))
        · exact isCTO_of_segCross_CTO hp'C hcr_r₁ hr₁_CTO
        · have hr₁_CTI : (openSegment ℝ q' r₁ ∩ convexHull ℝ (C : Set Point)).Nonempty :=
            Set.not_disjoint_iff_nonempty_inter.mp hr₁_CTO
          have hex_lc : ∃ s ∈ S_CC + S_T, LineCrossSeg (lineThrough q' r₁) s := by
            by_contra hno; push Not at hno
            exact hlp0 ((linePotential_eq_zero_iff ..).mpr hno)
          obtain ⟨s_bl, hs_bl_mem, hlc_bl⟩ := hex_lc
          rcases Multiset.mem_add.mp hs_bl_mem with hs_cc | hs_t
          · induction s_bl using Sym2.ind with | _ u v =>
            exact False.elim (not_lineCross_CC_of_CTI hconv hq'_out hr₁C hr₁_CTI
              (hvCC.mem_endpoints hs_cc (by simp)) (hvCC.mem_endpoints hs_cc (by simp))
              (crossingFree_iff.mp hcf _ (Multiset.mem_add.mpr (Or.inr hr₁_ST)) _
                (Multiset.mem_add.mpr (Or.inl hs_cc))) hlc_bl)
          · rcases hST_class s_bl hs_t with ⟨w_bl, hw_blC, rfl⟩ | ⟨w_bl, _, rfl⟩
            · -- `s(q, w_bl) ∈ S_T` crosses `lineThrough q' r₁`!
              rw [lineCrossSeg_lineThrough_iff hq'_ne_r₁] at hlc_bl
              set α := (-orient q' r₁ q) / (orient q' r₁ w_bl - orient q' r₁ q)
              have hden_ne : orient q' r₁ w_bl - orient q' r₁ q ≠ 0 := fun h0 ↦ by
                have heq : orient q' r₁ w_bl = orient q' r₁ q := sub_eq_zero.mp h0
                rw [heq] at hlc_bl; nlinarith [sq_nonneg (orient q' r₁ q)]
              have hα0 : 0 < α := by
                dsimp only [α]
                rcases lt_or_gt_of_ne (show orient q' r₁ q ≠ 0 from fun h ↦ by
                    rw [h, zero_mul] at hlc_bl; exact lt_irrefl 0 hlc_bl) with h1 | h1
                · exact div_pos (by linarith) (by nlinarith)
                · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
              have hα1 : α < 1 := by
                dsimp only [α]
                rcases lt_or_gt_of_ne (show orient q' r₁ q ≠ 0 from fun h ↦ by
                    rw [h, zero_mul] at hlc_bl; exact lt_irrefl 0 hlc_bl) with h1 | h1
                · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
                · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
              set z_bl : Point := (1 - α) • q + α • w_bl
              have hz_or : orient q' r₁ z_bl = 0 := by
                dsimp only [z_bl]; rw [orient_affine_comb]; dsimp only [α]
                field_simp [hden_ne]; ring
              obtain ⟨lam, hlam_eq⟩ := exists_affine_param_of_orient_eq_zero hq'_ne_r₁ hz_or
              have hlam0 : 0 < lam := not_neg_param_of_sep hsep hr₁C hw_blC hα0 hα1 hlam_eq
              have hw_ne_r₁ : w_bl ≠ r₁ := fun h ↦ by
                subst h; rw [orient_self_right, mul_zero] at hlc_bl; exact lt_irrefl 0 hlc_bl
              have hlam1 : 1 < lam := by
                by_contra hle; push Not at hle
                rcases eq_or_lt_of_le hle with rfl | hlt
                · simp only [sub_self, zero_smul, one_smul, zero_add] at hlam_eq
                  have hor_r : orient q' r₁ z_bl = 0 := hz_or
                  have hqw_ne : q ≠ w_bl := fun h ↦ by
                    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw_blC))
                  have h_or0 : orient q w_bl r₁ = 0 := by
                    rw [← hlam_eq]; dsimp only [z_bl]
                    rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
                  exact orient_ne_zero_of_inAffineGeneralPosition hgen
                    (Finset.mem_coe.mpr hqP)
                    (Finset.mem_coe.mpr (by
                      rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw_blC)))
                    (Finset.mem_coe.mpr (by
                      rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr₁C)))
                    hqw_ne hq_ne_r₁ hw_ne_r₁ h_or0
                · have hqw_ne : q ≠ w_bl := fun h ↦ by
                    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw_blC))
                  have hne_s : s(q, w_bl) ≠ s(q', r₁) := by
                    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact hqq' h1
                    · exact hq_out (h1 ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hr₁C))
                  have hcr_bl : SegCross s(q, w_bl) s(q', r₁) :=
                    segCross_of_inter_params_gen hgen (Finset.mem_coe.mpr hqP)
                      (Finset.mem_coe.mpr (by
                        rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw_blC)))
                      (Finset.mem_coe.mpr hq'P)
                      (Finset.mem_coe.mpr (by
                        rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr₁C)))
                      hqw_ne hq'_ne_r₁ hne_s hα0 hα1 hlam0 hlt hlam_eq
                  exact crossingFree_iff.mp hcf _ (Multiset.mem_add.mpr (Or.inr hs_t)) _
                    (Multiset.mem_add.mpr (Or.inr hr₁_ST)) hcr_bl
              exact isCTO_of_lineCross_beyond hconv hr₁C hw_blC hw_ne_r₁ hr₁_CTI hα0 hα1 hlam1
                hlam_eq
            · exfalso
              rw [lineCrossSeg_lineThrough_iff hq'_ne_r₁, orient_self_left, zero_mul] at hlc_bl
              exact lt_irrefl 0 hlc_bl
      -- Step 2: Prove `S_T' := s(q, r₁) ::ₘ R_T` + `S_CC` is crossing-free, and `s(q', p')`
      -- crosses ZERO segments of `S_T'`!
      let S_T' := s(q, r₁) ::ₘ R_T
      have hqr₁_no_CC : ∀ s ∈ S_CC, ¬ SegCross s(q, r₁) s := by
        intro s hs hcr
        induction s using Sym2.ind with | _ a b =>
        obtain ⟨t, u, ht0, ht1, hu0, hu1, hm_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
        have hm_open : (1 - t) • q + t • r₁ ∈ openSegment ℝ q r₁ :=
          ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
        have hm_hull : (1 - t) • q + t • r₁ ∈ convexHull ℝ (C : Set Point) := by
          rw [hm_eq]
          exact convex_convexHull ℝ _
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvCC.mem_endpoints hs (by simp))))
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvCC.mem_endpoints hs (by simp))))
            (by linarith) hu0.le (by ring)
        exact Set.disjoint_left.mp hqr₁_CTO hm_open hm_hull
      have hqr₁_no_RT : ∀ s ∈ R_T, ¬ SegCross s(q, r₁) s := by
        intro s hs
        rcases hST_class s (Multiset.mem_of_mem_erase hs) with ⟨w, _, rfl⟩ | ⟨w, hwC, rfl⟩
        · exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
        · refine not_segCross_closest_flip ht₁0 ht₁1 hu₁0 hu₁1 hx₁_eq
            (fun t u ht0 ht1 hu0 hu1 hmeq ↦ ?_)
          have hq'w_ne : q' ≠ w := fun h ↦ by
            subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC))
          have hne_seg : s(q, p') ≠ s(q', w) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hqq' h1
            · exact hq_out (h1 ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC))
          have hcr_w : SegCross s(q, p') s(q', w) :=
            segCross_of_inter_params_gen hgen (Finset.mem_coe.mpr hqP) (Finset.mem_coe.mpr hp'P)
              (Finset.mem_coe.mpr hq'P)
              (Finset.mem_coe.mpr (by
                rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)))
              hq_ne_p' hq'w_ne hne_seg ht0 ht1 hu0 hu1 hmeq
          obtain ⟨u'', _, _, _, _, hmeq''⟩ := htParamQ'_spec w hcr_w
          have ht_eq : t = tParamQ' w := by
            have hor1 := congrArg (fun pt ↦ orient q' w pt) hmeq
            have hor2 := congrArg (fun pt ↦ orient q' w pt) hmeq''
            rw [orient_affine_comb, orient_affine_comb, orient_self_left,
              orient_self_right] at hor1 hor2
            have hpc : ProperCross q p' q' w := (segCross_mk ..).mp hcr_w
            have hne : orient q' w p' - orient q' w q ≠ 0 := fun hz ↦ by
              have heq : orient q' w p' = orient q' w q := sub_eq_zero.mp hz
              have hlt := hpc.right_lt; rw [heq] at hlt; nlinarith [sq_nonneg (orient q' w q)]
            exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hne)
          rw [ht_eq]
          exact hr₁_min w (Finset.mem_filter.mpr ⟨hwC, Multiset.mem_of_mem_erase hs, hcr_w⟩)
      have hcf_new : CrossingFree (S_CC + S_T') := by
        have hrew : S_CC + S_T' = s(q, r₁) ::ₘ (S_CC + R_T) := by
          dsimp only [S_T']; rw [Multiset.add_cons]
        rw [hrew, crossingFree_iff]
        intro a ha b hb
        rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
          rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact not_segCross_self _
        · rcases Multiset.mem_add.mp hb' with h1 | h2
          · exact hqr₁_no_CC b h1
          · exact hqr₁_no_RT b h2
        · rcases Multiset.mem_add.mp ha' with h1 | h2
          · exact fun hc ↦ hqr₁_no_CC a h1 hc.symm
          · exact fun hc ↦ hqr₁_no_RT a h2 hc.symm
        · have hle : S_CC + R_T ≤ S_CC + S_T := by
            rw [hST_eq, Multiset.add_cons]; exact Multiset.le_cons_self _ _
          exact crossingFree_iff.mp hcf a (Multiset.mem_of_le hle ha') b
            (Multiset.mem_of_le hle hb')
      have hq'p'_no_ST' : ∀ s ∈ S_T', ¬ SegCross s(q', p') s := by
        have hord : (t₁_out = s(q, r₁) ∧ t₂_out = s(q', p')) ∨
            (t₁_out = s(q', p') ∧ t₂_out = s(q, r₁)) := by
          have ht1_mem : t₁_out ∈ (s(q, r₁) ::ₘ s(q', p') ::ₘ 0 : Multiset (Sym2 Point)) := by
            rw [← hpair2]; simp
          rcases Multiset.mem_cons.mp ht1_mem with ht1_eq | ht1_mem'
          · left; refine ⟨ht1_eq, ?_⟩
            rw [ht1_eq] at hpair2
            exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right s(q, r₁)).mp hpair2)
          · right
            have ht1_eq : t₁_out = s(q', p') := Multiset.mem_singleton.mp ht1_mem'
            refine ⟨ht1_eq, ?_⟩
            rw [ht1_eq] at hpair2
            have hsw := hpair2.trans (Multiset.pair_comm s(q, r₁) s(q', p'))
            exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right s(q', p')).mp hsw)
        intro s hs
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · intro hc; exact hf.not_segCross_out (by rw [h1, h2]; exact hc.symm)
          · intro hc; exact hf.not_segCross_out (by rw [h1, h2]; exact hc)
        · rcases hST_class s (Multiset.mem_of_mem_erase hs') with ⟨w, _, rfl⟩ | ⟨w, _, rfl⟩
          · have hno : ¬ SegCross s(q, w) s(q', r₁) :=
              crossingFree_iff.mp hcf _
                (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs'))) _
                (Multiset.mem_add.mpr (Or.inr hr₁_ST))
            have hprot := not_segCross_flip_q_any ((segCross_mk ..).mp hcr_r₁) hno hf
            rcases hord with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact fun hc ↦ hprot.2 (by rw [h2]; exact hc.symm)
            · exact fun hc ↦ hprot.1 (by rw [h1]; exact hc.symm)
          · exact not_segCross_of_shared_endpoint (p := q') (by simp) (by simp)
      -- Rewrite the goal into `s(q', p') ::ₘ (S_CC + S_T')`!
      have hrew_cur : t₁_out ::ₘ t₂_out ::ₘ (S_CC + R_T) = s(q', p') ::ₘ (S_CC + S_T') := by
        have h1 : t₁_out ::ₘ t₂_out ::ₘ (S_CC + R_T) =
            (t₁_out ::ₘ t₂_out ::ₘ 0) + (S_CC + R_T) := by
          rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
        rw [h1, hpair2]; dsimp only [S_T']
        rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add, Multiset.add_cons,
          Multiset.cons_swap]
      rw [hrew_cur]
      -- Step 3: Branch on whether `s(q, p')` is `CTO` or `CTI`!
      by_cases hp'_CTO : Disjoint (openSegment ℝ q p') (convexHull ℝ (C : Set Point))
      · -- `s(q, p')` is `CTO` → `s(q', p')` is `CTO` → crosses ZERO `CC`-segments too → DONE!
        have hq'p'_CTO : Disjoint (openSegment ℝ q' p') (convexHull ℝ (C : Set Point)) :=
          isCTO_of_segCross_CTO hr₁C hcr_r₁.symm hp'_CTO
        refine ReachableR.done ?_
        rw [crossingFree_iff]
        intro a ha b hb
        have hno_all : ∀ s ∈ S_CC + S_T', ¬ SegCross s(q', p') s := by
          intro s hs
          rcases Multiset.mem_add.mp hs with h1 | h2
          · intro hcr
            induction s using Sym2.ind with | _ u v =>
            obtain ⟨t, u', ht0, ht1, hu0, hu1, hm_eq⟩ :=
              ((segCross_mk ..).mp hcr).exists_inter_params
            have hm_open : (1 - t) • q' + t • p' ∈ openSegment ℝ q' p' :=
              ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
            have hm_hull : (1 - t) • q' + t • p' ∈ convexHull ℝ (C : Set Point) := by
              rw [hm_eq]
              exact convex_convexHull ℝ _
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvCC.mem_endpoints h1 (by simp))))
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvCC.mem_endpoints h1 (by simp))))
                (by linarith) hu0.le (by ring)
            exact Set.disjoint_left.mp hq'p'_CTO hm_open hm_hull
          · exact hq'p'_no_ST' s h2
        rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
          rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact not_segCross_self _
        · exact hno_all b hb'
        · exact fun hc ↦ hno_all a ha' hc.symm
        · exact crossingFree_iff.mp hcf_new a ha' b hb'
      · -- `s(q, p')` is `CTI` → Apply Quadrant Barrier + `stepA_farthest_outside` on `q'`!
        have hCTI_p' : (openSegment ℝ q p' ∩ convexHull ℝ (C : Set Point)).Nonempty :=
          Set.not_disjoint_iff_nonempty_inter.mp hp'_CTO
        have hcr_far_pc : ProperCross q p' q' r_far := (segCross_mk ..).mp hcr_far
        have hor1_ne : orient q p' q' ≠ 0 := fun h ↦ by
          have := hcr_far_pc.left_lt; rw [h, zero_mul] at this; exact lt_irrefl 0 this
        have hor2_ne : orient q' r_far p' ≠ 0 := fun h ↦ by
          have := hcr_far_pc.right_lt; rw [h, mul_zero] at this; exact lt_irrefl 0 this
        set sgn₁ : ℝ := if 0 < orient q p' q' then 1 else -1
        set sgn₂ : ℝ := if 0 < orient q' r_far p' then 1 else -1
        have hsgn₁_q' : 0 < sgn₁ * orient q p' q' := by
          dsimp only [sgn₁]; split_ifs with h
          · linarith
          · have : orient q p' q' < 0 := lt_of_le_of_ne (not_lt.mp h) hor1_ne; linarith
        have hsgn₂_p' : 0 < sgn₂ * orient q' r_far p' := by
          dsimp only [sgn₂]; split_ifs with h
          · linarith
          · have : orient q' r_far p' < 0 := lt_of_le_of_ne (not_lt.mp h) hor2_ne; linarith
        let C_act : Finset Point :=
          C.filter (fun x ↦ 0 ≤ sgn₁ * orient q p' x ∧ 0 < sgn₂ * orient q' r_far x)
        have hC_act_sub : C_act ⊆ C := Finset.filter_subset _ C
        have hp'_Cact : p' ∈ C_act := Finset.mem_filter.mpr
          ⟨hp'C, by rw [orient_self_right, mul_zero], hsgn₂_p'⟩
        let S_act := S_CC.filter (fun s ↦ ∀ x ∈ s, x ∈ C_act)
        let S_inact := S_CC.filter (fun s ↦ ¬ ∀ x ∈ s, x ∈ C_act)
        have hSCC_sp : S_CC = S_act + S_inact := (Multiset.filter_add_not _ S_CC).symm
        have hvAct : IsValidMultigraph C_act S_act := by
          rw [isValidMultigraph_iff]
          exact ⟨hvCC.generalPosition.subset (Finset.coe_subset.mpr hC_act_sub), fun s hs ↦
            ⟨hvCC.not_isDiag (Multiset.mem_filter.mp hs).1, (Multiset.mem_filter.mp hs).2⟩⟩
        have hvInact : IsValidMultigraph C S_inact := by
          rw [isValidMultigraph_iff]
          exact ⟨hvCC.generalPosition, fun s hs ↦
            ⟨hvCC.not_isDiag (Multiset.mem_filter.mp hs).1, fun x hx ↦
              hvCC.mem_endpoints (Multiset.mem_filter.mp hs).1 hx⟩⟩
        have hvST' : IsValidMultigraph P S_T' := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen, fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hs'
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hq_ne_r₁, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact hqP
            · rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr₁C)
          · exact ⟨hvRT.not_isDiag hs', fun x hx ↦ hvRT.mem_endpoints hs' hx⟩
        have hST'_inc : ∀ s ∈ S_T', q' ∈ s ∨ q ∈ s := by
          intro s hs
          rcases Multiset.mem_cons.mp hs with rfl | hs'
          · exact Or.inr (by simp)
          · exact (hT_inc s (Multiset.mem_of_mem_erase hs')).symm
        -- Every `openSegment ℝ q' x` (`x ∈ C_act`) and `openSegment ℝ a b` (`a, b ∈ C_act`,
        -- `a ≠ b`) lies strictly inside `Q_active`!
        have hopen_q'x : ∀ x ∈ C_act, ∀ y ∈ openSegment ℝ q' x,
            0 < sgn₁ * orient q p' y ∧ 0 < sgn₂ * orient q' r_far y := by
          intro x hx y hy
          have hx1 : 0 ≤ sgn₁ * orient q p' x := (Finset.mem_filter.mp hx).2.1
          have hx2 : 0 < sgn₂ * orient q' r_far x := (Finset.mem_filter.mp hx).2.2
          obtain ⟨a₁, a₂, ha₁0, ha₂0, hasum, hy_eq⟩ := hy
          rw [← hy_eq]
          constructor
          · rw [orient_comb₂ _ _ _ _ hasum]
            have : sgn₁ * (a₁ * orient q p' q' + a₂ * orient q p' x) =
                a₁ * (sgn₁ * orient q p' q') + a₂ * (sgn₁ * orient q p' x) := by ring
            rw [this]; nlinarith
          · rw [orient_comb₂ _ _ _ _ hasum, orient_self_left, mul_zero, zero_add]
            have : sgn₂ * (a₂ * orient q' r_far x) = a₂ * (sgn₂ * orient q' r_far x) := by ring
            rw [this]; exact mul_pos ha₂0 hx2
        have hopen_ab : ∀ a ∈ C_act, ∀ b ∈ C_act, a ≠ b → ∀ y ∈ openSegment ℝ a b,
            0 < sgn₁ * orient q p' y ∧ 0 < sgn₂ * orient q' r_far y := by
          intro a ha b hb hab y hy
          have haC := hC_act_sub ha
          have hbC := hC_act_sub hb
          have ha1 : 0 ≤ sgn₁ * orient q p' a := (Finset.mem_filter.mp ha).2.1
          have ha2 : 0 < sgn₂ * orient q' r_far a := (Finset.mem_filter.mp ha).2.2
          have hb1 : 0 ≤ sgn₁ * orient q p' b := (Finset.mem_filter.mp hb).2.1
          have hb2 : 0 < sgn₂ * orient q' r_far b := (Finset.mem_filter.mp hb).2.2
          have hor_pos : 0 < sgn₁ * orient q p' a ∨ 0 < sgn₁ * orient q p' b := by
            by_cases hap : a = p'
            · right
              have hbp : b ≠ p' := fun h ↦ hab (hap.trans h.symm)
              have hq_ne_b : q ≠ b := fun h ↦ by
                subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC))
              have hne : orient q p' b ≠ 0 :=
                orient_ne_zero_of_inAffineGeneralPosition hgen
                  (Finset.mem_coe.mpr hqP) (Finset.mem_coe.mpr hp'P)
                  (Finset.mem_coe.mpr (by
                    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
                  hq_ne_p' hq_ne_b hbp.symm
              have hs₁ne : sgn₁ ≠ 0 := fun h ↦ by
                rw [h, zero_mul] at hsgn₁_q'; exact lt_irrefl 0 hsgn₁_q'
              exact lt_of_le_of_ne hb1 (mul_ne_zero hs₁ne hne).symm
            · left
              have hq_ne_a : q ≠ a := fun h ↦ by
                subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
              have hne : orient q p' a ≠ 0 :=
                orient_ne_zero_of_inAffineGeneralPosition hgen
                  (Finset.mem_coe.mpr hqP) (Finset.mem_coe.mpr hp'P)
                  (Finset.mem_coe.mpr (by
                    rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
                  hq_ne_p' hq_ne_a (Ne.symm hap)
              have hs₁ne : sgn₁ ≠ 0 := fun h ↦ by
                rw [h, zero_mul] at hsgn₁_q'; exact lt_irrefl 0 hsgn₁_q'
              exact lt_of_le_of_ne ha1 (mul_ne_zero hs₁ne hne).symm
          obtain ⟨c₁, c₂, hc₁0, hc₂0, hcsum, hy_eq⟩ := hy
          rw [← hy_eq]
          constructor
          · rw [orient_comb₂ _ _ _ _ hcsum]
            have : sgn₁ * (c₁ * orient q p' a + c₂ * orient q p' b) =
                c₁ * (sgn₁ * orient q p' a) + c₂ * (sgn₁ * orient q p' b) := by ring
            rw [this]
            rcases hor_pos with h | h
            · exact add_pos_of_pos_of_nonneg (mul_pos hc₁0 h) (mul_nonneg hc₂0.le hb1)
            · exact add_pos_of_nonneg_of_pos (mul_nonneg hc₁0.le ha1) (mul_pos hc₂0 h)
          · rw [orient_comb₂ _ _ _ _ hcsum]
            have : sgn₂ * (c₁ * orient q' r_far a + c₂ * orient q' r_far b) =
                c₁ * (sgn₂ * orient q' r_far a) + c₂ * (sgn₂ * orient q' r_far b) := by ring
            rw [this]; exact add_pos (mul_pos hc₁0 ha2) (mul_pos hc₂0 hb2)
        -- Prove `disjoint_Qactive` for every `s ∈ S_inact`!
        have hInact_disj : ∀ s ∈ S_inact, ∀ u v : Point, s = s(u, v) →
            ∀ y ∈ openSegment ℝ u v,
              ¬ (0 < sgn₁ * orient q p' y ∧ 0 < sgn₂ * orient q' r_far y) := by
          intro s hs u v rfl y hy
          have hsCC := (Multiset.mem_filter.mp hs).1
          have hnot_all := (Multiset.mem_filter.mp hs).2
          have huC : u ∈ C := hvCC.mem_endpoints hsCC (by simp)
          have hvC : v ∈ C := hvCC.mem_endpoints hsCC (by simp)
          have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hvCC.not_isDiag hsCC)
          have hno_r : ¬ SegCross s(u, v) s(q', r_far) :=
            crossingFree_iff.mp hcf _ (Multiset.mem_add.mpr (Or.inl hsCC)) _
              (Multiset.mem_add.mpr (Or.inr hrf_mem))
          have hno_after : ∀ t δ : ℝ, 0 < t → t < 1 → 0 < δ → δ < 1 →
              (1 - t) • q + t • p' = (1 - δ) • u + δ • v → t ≤ t_far :=
            hmax_all s(u, v) (Multiset.mem_add.mpr (Or.inl hsCC)) u v rfl
          have hnot_both : ¬ ((0 ≤ sgn₁ * orient q p' u ∧ 0 < sgn₂ * orient q' r_far u) ∧
              (0 ≤ sgn₁ * orient q p' v ∧ 0 < sgn₂ * orient q' r_far v)) := by
            rintro ⟨hu_act, hv_act⟩
            apply hnot_all; intro x hx
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨huC, hu_act⟩
            · exact Finset.mem_filter.mpr ⟨hvC, hv_act⟩
          exact disjoint_Qactive_of_cc_not_mem_Cact hconv hP hgen hq_out hq'_out hp'C hrfC
            huC hvC huv hCTI_p' htf0 htf1 huf0 huf1 hxfar_eq hcr_far hno_r hno_after
            hsgn₁_q' hsgn₂_p' hnot_both hy
        have hInact_q' : ∀ s ∈ S_inact, ∀ x ∈ C_act, ¬ SegCross s(q', x) s := by
          intro s hs x hx hcr
          induction s using Sym2.ind with | _ u v =>
          obtain ⟨t, δ, ht0, ht1, hδ0, hδ1, hm_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
          set y : Point := (1 - t) • q' + t • x
          have hy_q'x : y ∈ openSegment ℝ q' x := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
          have hy_uv : y ∈ openSegment ℝ u v := ⟨1 - δ, δ, by linarith, hδ0, by ring, hm_eq.symm⟩
          exact hInact_disj s(u, v) hs u v rfl y hy_uv (hopen_q'x x hx y hy_q'x)
        have hInact_cc : ∀ a ∈ C_act, ∀ b ∈ C_act, ∀ s ∈ S_inact, ¬ SegCross s(a, b) s := by
          intro a ha b hb s hs hcr
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hcr.not_isDiag_left
          induction s using Sym2.ind with | _ u v =>
          obtain ⟨t, δ, ht0, ht1, hδ0, hδ1, hm_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
          set y : Point := (1 - t) • a + t • b
          have hy_ab : y ∈ openSegment ℝ a b := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
          have hy_uv : y ∈ openSegment ℝ u v := ⟨1 - δ, δ, by linarith, hδ0, by ring, hm_eq.symm⟩
          exact hInact_disj s(u, v) hs u v rfl y hy_uv (hopen_ab a ha b hb hab y hy_ab)
        -- Prove `∀ x ∈ C_act, ∀ s ∈ S_T', ¬ SegCross s(q', x) s` via `disjoint_Qactive_of_q_seg`!
        have hQ_no_ST' : ∀ x ∈ C_act, ∀ s ∈ S_T', ¬ SegCross s(q', x) s := by
          intro x hx s hs hcr
          have hs_class : (∃ w ∈ C, s = s(q, w)) ∨ (∃ w ∈ C, s = s(q', w)) := by
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact Or.inl ⟨r₁, hr₁C, rfl⟩
            · exact hST_class s (Multiset.mem_of_mem_erase hs')
          rcases hs_class with ⟨w, hwC, rfl⟩ | ⟨w, _, rfl⟩
          · have hno_qw : ¬ SegCross s(q, w) s(q', r_far) := by
              rcases Multiset.mem_cons.mp hs with h_eq | hs'
              · have hrw : r₁ = w := by
                  rcases Sym2.eq_iff.mp h_eq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h.symm
                  · exact absurd h hq_ne_r₁
                rw [← hrw]
                by_cases hrf_eq : r_far = r₁
                · rw [hrf_eq]
                  exact not_segCross_of_shared_endpoint (p := r₁) (by simp) (by simp)
                · have hrf_RT : s(q', r_far) ∈ R_T := by
                    have hne : s(q', r_far) ≠ s(q', r₁) := by
                      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                      · exact hrf_eq h2
                      · exact hq'_out (h1 ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hr₁C))
                    exact (Multiset.mem_erase_of_ne hne).mpr hrf_mem
                  exact hqr₁_no_RT s(q', r_far) hrf_RT
              · exact crossingFree_iff.mp hcf _
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs'))) _
                  (Multiset.mem_add.mpr (Or.inr hrf_mem))
            obtain ⟨t, δ, ht0, ht1, hδ0, hδ1, hm_eq⟩ :=
              ((segCross_mk ..).mp hcr).exists_inter_params
            set y : Point := (1 - t) • q' + t • x
            have hy_q'x : y ∈ openSegment ℝ q' x := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
            have hy_qw : y ∈ openSegment ℝ q w := ⟨1 - δ, δ, by linarith, hδ0, by ring, hm_eq.symm⟩
            exact disjoint_Qactive_of_q_seg hP hgen hsep hq_out hq'_out hrfC hwC hcr_far hno_qw
              hsgn₁_q' hsgn₂_p' hy_qw (hopen_q'x x hx y hy_q'x)
          · exact not_segCross_of_shared_endpoint (p := q') (by simp) (by simp) hcr
        -- Call `stepA_farthest_outside` on `q'` with `S_act`, `S_inact`, `S_T'`!
        have hP' : P = insert q' (insert q C) := by rw [hP, Finset.insert_comm]
        have hSact_card : S_act.card ≤ n := by
          have h1 : S_act.card ≤ S_CC.card := Multiset.card_le_card (Multiset.filter_le _ S_CC)
          have h2 : S_CC.card ≤ (S_CC + S_T).card := by rw [Multiset.card_add]; omega
          omega
        have hcf_act : CrossingFree (S_act + S_inact + S_T') := by rwa [← hSCC_sp]
        have hstep := stepA_farthest_outside hconv hq'_out hq_out hP' hgen n C_act S_act S_inact
          S_T' p' hSact_card hC_act_sub hp'_Cact hvAct hvInact hvST' hST'_inc hcf_act hInact_q'
          hInact_cc
        rw [← hSCC_sp] at hstep
        refine (hstep.mono_pred (fun W hW ↦ ?_)).mono_budget ?_
        · rcases hW with ⟨p'', S_act', rfl, hp''_act, _, _, hcfW, hterm⟩
          rcases hterm with hno_all | ⟨r_hit, _, _, _, hr_ST', hcr_hit, _⟩
          · rw [crossingFree_iff]; intro a ha b hb
            rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
              rcases Multiset.mem_cons.mp hb with rfl | hb'
            · exact not_segCross_self _
            · exact hno_all b hb'
            · exact fun hc ↦ hno_all a ha' hc.symm
            · exact crossingFree_iff.mp hcfW a ha' b hb'
          · exact False.elim (hQ_no_ST' p'' hp''_act s(q, r_hit) hr_ST' hcr_hit)
        · have hle2 := fTTI_two_prev_le' hn2 hdn hw2; omega

/-! ### Main `TTO` Induction and Combined Theorem 3.4 (`thm:2OutsideR`) -/

/-- Strong induction on `w` bounding `degSum {q, q'} S` in the `TTO` case when `v_sep` strictly
separates `q'` from `insert q C`. -/
private theorem thm_2OutsideR_TTO_ordered {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' v_sep : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTO : Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point)))
    (hsep : ∀ x ∈ insert q C, inner ℝ v_sep x < inner ℝ v_sep q')
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d) {n : ℕ} (hn2 : 2 ≤ n) (hdn : n / 2 ≤ d n) :
    ∀ (w : ℕ) (S : Multiset (Sym2 Point)),
      S.card ≤ n → IsValidMultigraph P S → degSum ({q, q'} : Finset Point) S ≤ w →
      UntangleR S (fTTO d n w) := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro S hcard hv hdeg
    -- Base case `w = 0`: pure `CC`!
    by_cases hw0 : w = 0
    · subst hw0
      have hdeg0 : degSum ({q, q'} : Finset Point) S = 0 := by omega
      rw [degSum_pair_eq' hqq'] at hdeg0
      have hq0 : vertexDegree S q = 0 := by omega
      have hq'0 : vertexDegree S q' = 0 := by omega
      have hvC : IsValidMultigraph C S := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (by
          rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
          fun s hs ↦ ⟨hv.not_isDiag hs, fun x hx ↦ ?_⟩⟩
        have hxP : x ∈ insert q (insert q' C) := hP ▸ hv.mem_endpoints hs hx
        rcases Finset.mem_insert.mp hxP with rfl | hx'
        · have : 1 ≤ vertexDegree S x := by
            rw [vertexDegree_eq_card_filter]
            exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hx⟩⟩
          omega
        · rcases Finset.mem_insert.mp hx' with rfl | hxC
          · have : 1 ≤ vertexDegree S x := by
              rw [vertexDegree_eq_card_filter]
              exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hx⟩⟩
            omega
          · exact hxC
      simpa [fTTO] using hd.untangleR hconv hvC hcard
    -- If `s(q, q') ∈ S`, drop it (`isUncrossable_TT_of_TTO`) → `ih (w - 2)`!
    by_cases hTT : s(q, q') ∈ S
    · set R := S.erase s(q, q')
      have hS_eq : S = s(q, q') ::ₘ R := (Multiset.cons_erase hTT).symm
      have hvR : IsValidMultigraph P R := by
        rw [isValidMultigraph_iff]
        exact ⟨hgen, fun s hs ↦ ⟨hv.not_isDiag (Multiset.mem_of_mem_erase hs),
          fun x hx ↦ hv.mem_endpoints (Multiset.mem_of_mem_erase hs) hx⟩⟩
      have hR_card : R.card ≤ n := by
        have := congrArg Multiset.card hS_eq; rw [Multiset.card_cons] at this; omega
      have hdegR : degSum ({q, q'} : Finset Point) R + 2 ≤ w := by
        have := degSum_pair_cons_TT' hqq' R; rw [← hS_eq] at this; omega
      have hsub := ih (w - 2) (by omega) R hR_card hvR (by omega)
      rw [hS_eq]
      exact (untangleR_cons_of_uncrossable hvR (isUncrossable_TT_of_TTO hP hTTO) hsub).mono_budget
        (fTTI_mono' d n (by omega))
    -- If `vertexDegree S q = 0` or `vertexDegree S q' = 0`: single-point removal!
    by_cases hq0 : vertexDegree S q = 0
    · have hv1 : IsValidMultigraph (C ∪ {q'}) S := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (by
          rw [hP, Finset.union_comm, Finset.singleton_union]; exact Finset.subset_insert _ _)),
          fun s hs ↦ ⟨hv.not_isDiag hs, fun x hx ↦ ?_⟩⟩
        have hxP : x ∈ insert q (insert q' C) := hP ▸ hv.mem_endpoints hs hx
        rcases Finset.mem_insert.mp hxP with rfl | hx'
        · have : 1 ≤ vertexDegree S x := by
            rw [vertexDegree_eq_card_filter]
            exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hx⟩⟩
          omega
        · rw [Finset.union_comm, Finset.singleton_union]; exact hx'
      have hdeg_q' : vertexDegree S q' ≤ w := by rw [degSum_pair_eq' hqq'] at hdeg; omega
      refine (untangleR_one_point hconv rfl hd hv1 hcard).mono_budget ?_
      calc d n + vertexDegree S q' * n ≤ d n + w * n :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hdeg_q') _
        _ ≤ fTTO d n w := fTTI_one_pt_le hn2 hdn (by omega)
    by_cases hq'0 : vertexDegree S q' = 0
    · have hv1 : IsValidMultigraph (C ∪ {q}) S := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen.subset (Finset.coe_subset.mpr (by
          rw [hP, Finset.insert_comm, Finset.union_comm, Finset.singleton_union]
          exact Finset.subset_insert _ _)),
          fun s hs ↦ ⟨hv.not_isDiag hs, fun x hx ↦ ?_⟩⟩
        have hxP : x ∈ insert q (insert q' C) := hP ▸ hv.mem_endpoints hs hx
        rcases Finset.mem_insert.mp hxP with rfl | hx'
        · simp
        · rcases Finset.mem_insert.mp hx' with rfl | hxC
          · have : 1 ≤ vertexDegree S x := by
              rw [vertexDegree_eq_card_filter]
              exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr ⟨hs, hx⟩⟩
            omega
          · exact Finset.mem_union_left _ hxC
      have hdeg_q : vertexDegree S q ≤ w := by rw [degSum_pair_eq' hqq'] at hdeg; omega
      refine (untangleR_one_point hconv rfl hd hv1 hcard).mono_budget ?_
      calc d n + vertexDegree S q * n ≤ d n + w * n :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hdeg_q) _
        _ ≤ fTTO d n w := fTTI_one_pt_le hn2 hdn (by omega)
    -- Now `w ≥ 2`, `s(q, q') ∉ S`, `vertexDegree S q ≥ 1`, `vertexDegree S q' ≥ 1`!
    have hw2 : 2 ≤ w := by rw [degSum_pair_eq' hqq'] at hdeg; omega
    -- Phase 1: pick a `q`-segment `s(q, p) ∈ S` (`p ∈ C`)!
    have hex_q : ∃ p ∈ C, s(q, p) ∈ S := by
      have hpos : 0 < (S.filter (fun s ↦ q ∈ s)).card := by
        rw [← vertexDegree_eq_card_filter]; omega
      obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      have hsS := (Multiset.mem_filter.mp hs).1
      have hqs := (Multiset.mem_filter.mp hs).2
      induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hv.not_isDiag hsS)
      simp only [Sym2.mem_iff] at hqs
      rcases hqs with rfl | rfl
      · have hbP : b ∈ insert q (insert q' C) := hP ▸ hv.mem_endpoints hsS (by simp)
        rcases Finset.mem_insert.mp hbP with rfl | hb'
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp hb' with rfl | hbC
          · exact absurd hsS hTT
          · exact ⟨b, hbC, hsS⟩
      · have haP : a ∈ insert q (insert q' C) := hP ▸ hv.mem_endpoints hsS (by simp)
        rcases Finset.mem_insert.mp haP with rfl | ha'
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp ha' with rfl | haC
          · rw [Sym2.eq_swap] at hsS; exact absurd hsS hTT
          · rw [Sym2.eq_swap] at hsS; exact ⟨a, haC, hsS⟩
    obtain ⟨p, hpC, hqp_S⟩ := hex_q
    set S₀ := S.erase s(q, p)
    have hS_eq : S = s(q, p) ::ₘ S₀ := (Multiset.cons_erase hqp_S).symm
    have hvS₀ : IsValidMultigraph P S₀ := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen, fun s hs ↦ ⟨hv.not_isDiag (Multiset.mem_of_mem_erase hs),
        fun x hx ↦ hv.mem_endpoints (Multiset.mem_of_mem_erase hs) hx⟩⟩
    have hS₀_card : S₀.card + 1 ≤ n := by
      have := congrArg Multiset.card hS_eq; rw [Multiset.card_cons] at this; omega
    have hdegS₀ : degSum ({q, q'} : Finset Point) S₀ ≤ w - 1 := by
      have := degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inl rfl) hpC S₀
      rw [← hS_eq] at this; omega
    -- Untangle `S₀` by `ih (w - 1)`!
    have hph1 := (((ih (w - 1) (by omega) S₀ (by omega) hvS₀ hdegS₀).and_valid
      hvS₀).and_card_and_degSum ({q, q'} : Finset Point)).add_right (U := {s(q, p)})
    have hrew1 : S₀ + {s(q, p)} = S := by
      rw [add_comm, Multiset.singleton_add, ← hS_eq]
    rw [hrew1] at hph1
    set remBudget := fTTO d n w - fTTO d n (w - 1)
    have hf_split : fTTO d n w = fTTO d n (w - 1) + remBudget := by
      have hle : fTTO d n (w - 1) ≤ fTTO d n w := fTTI_mono' d n (by omega)
      omega
    rw [hf_split]
    refine hph1.trans (fun W₁ hW₁ ↦ ?_)
    rcases hW₁ with ⟨S₁, rfl, ⟨⟨hcfS₁, hvS₁⟩, hcardS₁, hdegS₁⟩⟩
    rw [add_comm, Multiset.singleton_add]
    have hS₁_card_lt : S₁.card + 1 ≤ n := by omega
    have hdegS₁_le : degSum ({q, q'} : Finset Point) S₁ ≤ w - 1 := by omega
    -- If `s(q, q') ∈ S₁`, drop it (`isUncrossable_TT_of_TTO`) → `ih (w - 2)`!
    by_cases hTT₁ : s(q, q') ∈ S₁
    · set R₁ := S₁.erase s(q, q')
      have hS₁_eq : S₁ = s(q, q') ::ₘ R₁ := (Multiset.cons_erase hTT₁).symm
      have hqp_ne : q ≠ p := fun h ↦ by
        subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
      have hv_qR₁ : IsValidMultigraph P (s(q, p) ::ₘ R₁) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun s hs ↦ ?_⟩
        rcases Multiset.mem_cons.mp hs with rfl | hs'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqp_ne, fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · rw [hP]; simp
          · rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC)
        · exact ⟨hvS₁.not_isDiag (Multiset.mem_of_mem_erase hs'),
            fun x hx ↦ hvS₁.mem_endpoints (Multiset.mem_of_mem_erase hs') hx⟩
      have hdeg_qR₁ : degSum ({q, q'} : Finset Point) (s(q, p) ::ₘ R₁) ≤ w - 2 := by
        have h1 := degSum_pair_cons_TT' hqq' R₁
        have h2 := degSum_pair_cons_CT' hq_out hq'_out hqq' (Or.inl rfl) hpC R₁
        rw [← hS₁_eq] at h1; omega
      have hcard_qR₁ : (s(q, p) ::ₘ R₁).card ≤ n := by
        have := congrArg Multiset.card hS₁_eq
        rw [Multiset.card_cons] at this ⊢; omega
      have hsub := ih (w - 2) (by omega) (s(q, p) ::ₘ R₁) hcard_qR₁ hv_qR₁ hdeg_qR₁
      have hrew_tt : s(q, p) ::ₘ S₁ = s(q, q') ::ₘ (s(q, p) ::ₘ R₁) := by
        rw [hS₁_eq, Multiset.cons_swap]
      rw [hrew_tt]
      refine (untangleR_cons_of_uncrossable hv_qR₁ (isUncrossable_TT_of_TTO hP hTTO)
        hsub).mono_budget ?_
      have hle1 : fTTO d n (w - 2) ≤ fTTO d n (w - 1) := fTTI_mono' d n (by omega)
      have hle2 := fTTI_two_prev_le' hn2 hdn hw2; omega
    -- Phase 2: Split `S₁ = S_CC + S_T` and run `stepA_farthest_outside` (`≤ n` flips)!
    let S_CC := S₁.filter (fun s ↦ ¬ (q ∈ s ∨ q' ∈ s))
    let S_T := S₁.filter (fun s ↦ q ∈ s ∨ q' ∈ s)
    have hS₁_sp : S₁ = S_CC + S_T :=
      (Multiset.filter_add_not (fun s ↦ ¬ (q ∈ s ∨ q' ∈ s)) S₁).symm.trans (by
        congr 1; exact Multiset.filter_congr (fun _ _ ↦ not_not))
    have hvCC : IsValidMultigraph C S_CC := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen.subset (Finset.coe_subset.mpr (by
        rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
        fun s hs ↦ ?_⟩
      have hsS₁ := (Multiset.mem_filter.mp hs).1
      have hnotT := (Multiset.mem_filter.mp hs).2
      push Not at hnotT
      refine ⟨hvS₁.not_isDiag hsS₁, fun x hx ↦ ?_⟩
      have hxP : x ∈ insert q (insert q' C) := hP ▸ hvS₁.mem_endpoints hsS₁ hx
      rcases Finset.mem_insert.mp hxP with rfl | hx'
      · exact absurd hx hnotT.1
      · rcases Finset.mem_insert.mp hx' with rfl | hxC
        · exact absurd hx hnotT.2
        · exact hxC
    have hvT : IsValidMultigraph P S_T := by
      rw [isValidMultigraph_iff]
      exact ⟨hgen, fun s hs ↦ ⟨hvS₁.not_isDiag (Multiset.mem_filter.mp hs).1,
        fun x hx ↦ hvS₁.mem_endpoints (Multiset.mem_filter.mp hs).1 hx⟩⟩
    have hT_inc : ∀ s ∈ S_T, q ∈ s ∨ q' ∈ s := fun _ hs ↦ (Multiset.mem_filter.mp hs).2
    have hnoTT_ST : s(q, q') ∉ S_T := fun h ↦ hTT₁ (Multiset.mem_filter.mp h).1
    have hSCC_card : S_CC.card ≤ n := by
      have : S_CC.card ≤ S₁.card := Multiset.card_le_card (Multiset.filter_le _ S₁); omega
    have hcf_sp : CrossingFree (S_CC + 0 + S_T) := by simpa [← hS₁_sp] using hcfS₁
    have hstepA := stepA_farthest_outside hconv hq_out hq'_out hP hgen n C S_CC 0 S_T p
      hSCC_card (Finset.Subset.refl C) hpC hvCC
      (by rw [isValidMultigraph_iff]; exact ⟨hvCC.generalPosition,
        fun _ h ↦ absurd h (Multiset.notMem_zero _)⟩)
      hvT hT_inc hcf_sp
      (fun _ h ↦ absurd h (Multiset.notMem_zero _))
      (fun _ _ _ _ _ h ↦ absurd h (Multiset.notMem_zero _))
    simp only [add_zero] at hstepA
    rw [← hS₁_sp] at hstepA
    have hrem_ge_n : n ≤ remBudget := by
      have hle2 := fTTI_two_prev_le' hn2 hdn hw2; omega
    have hrem_split : remBudget = n + (fTTO d n w - fTTO d n (w - 1) - n) := by omega
    rw [hrem_split]
    refine hstepA.trans (fun W₂ hW₂ ↦ ?_)
    rcases hW₂ with ⟨p', S_CC', rfl, hp'C, hvCC', hcardCC', hcfW₂, hterm⟩
    rcases hterm with hno_cr | ⟨r_far, t_far, u_far, hrfC, hrf_mem, hcr_far,
      htf0, htf1, huf0, huf1, hxfar_eq, hmax_all⟩
    · -- Already crossing-free!
      refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
      rw [crossingFree_iff]; intro a ha b hb
      rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
        rcases Multiset.mem_cons.mp hb with rfl | hb'
      · exact not_segCross_self _
      · exact hno_cr b hb'
      · exact fun hc ↦ hno_cr a ha' hc.symm
      · exact crossingFree_iff.mp hcfW₂ a ha' b hb'
    · -- Phase 3: globally farthest crossing is `s(q', r_far) ∈ S_T`!
      have hcardW₂_lt : (S_CC' + S_T).card + 1 ≤ n := by
        rw [Multiset.card_add, hcardCC', ← Multiset.card_add, ← hS₁_sp]; exact hS₁_card_lt
      have hdegW₂ : degSum ({q, q'} : Finset Point) (S_CC' + S_T) ≤ w - 1 := by
        have hdeg_CC0 : ∀ M : Multiset (Sym2 Point), IsValidMultigraph C M →
            degSum ({q, q'} : Finset Point) M = 0 := by
          intro M hvM
          rw [degSum_pair_eq' hqq', vertexDegree_eq_card_filter, vertexDegree_eq_card_filter]
          have h1 : M.filter (fun s ↦ q ∈ s) = 0 := by
            rw [Multiset.filter_eq_nil]; intro s hs hqs
            exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvM.mem_endpoints hs hqs)))
          have h2 : M.filter (fun s ↦ q' ∈ s) = 0 := by
            rw [Multiset.filter_eq_nil]; intro s hs hq's
            exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvM.mem_endpoints hs hq's)))
          rw [h1, h2, Multiset.card_zero]
        rw [degSum_add, hdeg_CC0 S_CC' hvCC', zero_add]
        rw [hS₁_sp, degSum_add, hdeg_CC0 S_CC hvCC, zero_add] at hdegS₁_le
        exact hdegS₁_le
      exact tto_phase3_step hconv hq_out hq'_out hqq' hTTO hsep hP hgen hn2 hdn hw2 hp'C hrfC
        hvCC' hvT hT_inc hnoTT_ST hcfW₂ hcardW₂_lt hdegW₂ hrf_mem htf0 htf1 huf0 huf1 hxfar_eq
        hcr_far hmax_all ih

/-- Complete `O(2^t · d_conv(n))` removal-choice untangling in the `TTO` case
`Disjoint (openSegment ℝ q q') (convexHull ℝ C)`. -/
theorem thm_2OutsideR_TTO {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_out : q' ∉ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hTTO : Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point)))
    {P : Finset Point} (hP : P = insert q (insert q' C))
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S)
    {n : ℕ} (hcard : S.card ≤ n) :
    UntangleR S (14 * 2 ^ (tSegCount ({q, q'} : Finset Point) S) * d n) := by
  classical
  -- Base case `S.card ≤ 1`: already crossing-free in `0` flips!
  by_cases hS1 : S.card ≤ 1
  · refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
    rw [crossingFree_iff]; intro a ha b hb
    have hab : a = b := by
      have h1 := Multiset.cons_erase ha
      have hcard0 : (S.erase a).card = 0 := by
        have := congrArg Multiset.card h1; rw [Multiset.card_cons] at this; omega
      have hnil : S.erase a = 0 := Multiset.card_eq_zero.mp hcard0
      rw [← h1, hnil] at hb
      exact (Multiset.mem_singleton.mp hb).symm
    rw [hab]; exact not_segCross_self _
  have hn2 : 2 ≤ n := by omega
  have hdn : n / 2 ≤ d n := half_le_of_isConvexUntangleBoundR hd n
  have hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point) := hv.generalPosition
  -- Strip all uncrossable `s(q, q')` segments in `0` flips so `degSum {q, q'} S_noTT ≤ tSegCount`!
  let S_TT := S.filter (fun s ↦ s = s(q, q'))
  let S_noTT := S.filter (fun s ↦ s ≠ s(q, q'))
  have hS_sp : S = S_TT + S_noTT := (Multiset.filter_add_not _ S).symm
  have hv_noTT : IsValidMultigraph P S_noTT := by
    rw [isValidMultigraph_iff]
    exact ⟨hgen, fun s hs ↦ ⟨hv.not_isDiag (Multiset.mem_filter.mp hs).1,
      fun x hx ↦ hv.mem_endpoints (Multiset.mem_filter.mp hs).1 hx⟩⟩
  have hnoTT_card : S_noTT.card ≤ n :=
    (Multiset.card_le_card (Multiset.filter_le _ S)).trans hcard
  have hdeg_le_tSeg : degSum ({q, q'} : Finset Point) S_noTT ≤
      tSegCount ({q, q'} : Finset Point) S := by
    have hdisj : Disjoint (S_noTT.filter (fun s ↦ q ∈ s)) (S_noTT.filter (fun s ↦ q' ∈ s)) := by
      rw [Multiset.disjoint_left]; intro s hs1 hs2
      have hs_ne : s ≠ s(q, q') := (Multiset.mem_filter.mp (Multiset.mem_filter.mp hs1).1).2
      have hqs := (Multiset.mem_filter.mp hs1).2
      have hq's := (Multiset.mem_filter.mp hs2).2
      induction s using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at hqs hq's
      rcases hqs with rfl | rfl <;> rcases hq's with rfl | rfl
      · exact hqq' rfl
      · exact hs_ne rfl
      · exact hs_ne Sym2.eq_swap
      · exact hqq' rfl
    have hsum : ∀ A : Multiset (Sym2 Point),
        Disjoint (A.filter (fun s ↦ q ∈ s)) (A.filter (fun s ↦ q' ∈ s)) →
        (A.filter (fun s ↦ q ∈ s)) + (A.filter (fun s ↦ q' ∈ s)) =
          A.filter (fun s ↦ ∃ p ∈ ({q, q'} : Finset Point), p ∈ s) := by
      intro A hAd
      ext s
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases hmem : s ∈ A
      · by_cases h1 : q ∈ s <;> by_cases h2 : q' ∈ s
        · exact False.elim (Multiset.disjoint_left.mp hAd
            (Multiset.mem_filter.mpr ⟨hmem, h1⟩) (Multiset.mem_filter.mpr ⟨hmem, h2⟩))
        · have hex : ∃ p ∈ ({q, q'} : Finset Point), p ∈ s := ⟨q, by simp, h1⟩
          simp only [h1, h2, hex, ↓reduceIte, add_zero]
        · have hex : ∃ p ∈ ({q, q'} : Finset Point), p ∈ s := ⟨q', by simp, h2⟩
          simp only [h1, h2, hex, ↓reduceIte, zero_add]
        · have hnex : ¬ ∃ p ∈ ({q, q'} : Finset Point), p ∈ s := by
            rintro ⟨p, hp, hps⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> contradiction
          simp only [h1, h2, hnex, ↓reduceIte, add_zero]
      · have h0 : Multiset.count s A = 0 := Multiset.count_eq_zero.mpr hmem
        simp only [h0, ite_self, add_zero]
    rw [degSum_pair_eq' hqq', vertexDegree_eq_card_filter, vertexDegree_eq_card_filter,
      ← Multiset.card_add, hsum S_noTT hdisj, tSegCount_eq_card_filter]
    exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ S))
  -- Strip `S_TT` via `isUncrossable_TT_of_TTO`!
  have hstrip : ∀ (L M : Multiset (Sym2 Point)) (k : ℕ),
      (∀ s ∈ L, s = s(q, q')) → IsValidMultigraph P M → UntangleR M k → UntangleR (L + M) k := by
    intro L
    induction L using Multiset.induction_on with
    | empty => intro M k _ _ hM; rwa [zero_add]
    | @cons s L' ihL =>
      intro M k hL hvM hM
      have hs_eq : s = s(q, q') := hL s (Multiset.mem_cons_self _ _)
      subst hs_eq
      have hL' : ∀ r ∈ L', r = s(q, q') := fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)
      have hv_LM : IsValidMultigraph P (L' + M) := by
        rw [isValidMultigraph_iff]
        refine ⟨hgen, fun r hr ↦ ?_⟩
        rcases Multiset.mem_add.mp hr with h1 | h2
        · rw [hL' r h1]
          refine ⟨Sym2.mk_isDiag_iff.not.mpr hqq', fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> (rw [hP]; simp)
        · exact ⟨hvM.not_isDiag h2, fun x hx ↦ hvM.mem_endpoints h2 hx⟩
      rw [Multiset.cons_add]
      exact untangleR_cons_of_uncrossable hv_LM (isUncrossable_TT_of_TTO hP hTTO)
        (ihL M k hL' hvM hM)
  have hcore : UntangleR S_noTT (fTTO d n (tSegCount ({q, q'} : Finset Point) S)) := by
    rcases exists_extreme_sep_TTO hq_out hq'_out hqq' hTTO with ⟨v_sep, hsep⟩ | ⟨v_sep, hsep⟩
    · exact thm_2OutsideR_TTO_ordered hconv hq_out hq'_out hqq' hTTO hsep hP hgen hd hn2 hdn
        (tSegCount ({q, q'} : Finset Point) S) S_noTT hnoTT_card hv_noTT hdeg_le_tSeg
    · have hP' : P = insert q' (insert q C) := by rw [hP, Finset.insert_comm]
      have hTTO' : Disjoint (openSegment ℝ q' q) (convexHull ℝ (C : Set Point)) := by
        rw [openSegment_symm]; exact hTTO
      have hpair_comm : ({q', q} : Finset Point) = {q, q'} := Finset.pair_comm q' q
      exact thm_2OutsideR_TTO_ordered hconv hq'_out hq_out hqq'.symm hTTO' hsep hP' hgen hd hn2 hdn
        (tSegCount ({q, q'} : Finset Point) S) S_noTT hnoTT_card hv_noTT
        (by rwa [hpair_comm])
  have hgoal : UntangleR (S_TT + S_noTT) (14 * 2 ^ (tSegCount ({q, q'} : Finset Point) S) * d n) :=
    (hstrip S_TT S_noTT _ (fun _ hs ↦ (Multiset.mem_filter.mp hs).2) hv_noTT hcore).mono_budget
      (fTTI_le' d n _)
  rwa [← hS_sp] at hgoal

/-- **Theorem 3.4 (`thm:2OutsideR`)**: Consider a valid multigraph `(P, S)` with `P = C ∪ T` where
`C` is in convex position, every point of `T` lies outside `convexHull ℝ C`, and `T.card ≤ 2`.
Let `n ≥ |S|` and `t = degSum T S` be the sum of the degrees of the points in `T`. Then there
exists a removal-choice untangle sequence of length at most `14 * 2 ^ t * d n`, where `d` is any
convex removal-choice untangling bound (`IsConvexUntangleBoundR d`). -/
theorem thm_2OutsideR {C T P : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hP : P = C ∪ T)
    (hT_out : ∀ q ∈ T, q ∉ convexHull ℝ (C : Set Point))
    (hT_card : T.card ≤ 2)
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S)
    {n : ℕ} (hcard : S.card ≤ n) :
    UntangleR S (14 * 2 ^ (degSum T S) * d n) := by
  classical
  have ht_le_deg : tSegCount T S ≤ degSum T S := by
    rw [tSegCount_eq_card_filter, degSum_eq_sum]
    have hle : (S.filter (fun s ↦ ∃ p ∈ T, p ∈ s)).card ≤
        ∑ p ∈ T, (S.filter (fun s ↦ p ∈ s)).card := by
      clear hconv hP hT_out hT_card hd hv hcard
      induction S using Multiset.induction_on with
      | empty => simp
      | @cons s S' ih =>
        by_cases hex : ∃ p ∈ T, p ∈ s
        · obtain ⟨p₀, hp₀T, hp₀s⟩ := hex
          rw [Multiset.filter_cons_of_pos S' (show ∃ p ∈ T, p ∈ s from ⟨p₀, hp₀T, hp₀s⟩),
            Multiset.card_cons]
          have hsum_ge : (∑ p ∈ T, (S'.filter (fun r ↦ p ∈ r)).card) + 1 ≤
              ∑ p ∈ T, ((s ::ₘ S').filter (fun r ↦ p ∈ r)).card := by
            have hpt : ∀ p ∈ T, (S'.filter (fun r ↦ p ∈ r)).card + (if p = p₀ then 1 else 0) ≤
                ((s ::ₘ S').filter (fun r ↦ p ∈ r)).card := by
              intro p _
              by_cases hp : p ∈ s
              · rw [Multiset.filter_cons_of_pos S' hp, Multiset.card_cons]
                split_ifs <;> omega
              · rw [Multiset.filter_cons_of_neg S' hp]
                have hne : p ≠ p₀ := fun h ↦ hp (h ▸ hp₀s)
                simp [hne]
            calc (∑ p ∈ T, (S'.filter (fun r ↦ p ∈ r)).card) + 1
                = ∑ p ∈ T, ((S'.filter (fun r ↦ p ∈ r)).card + if p = p₀ then 1 else 0) := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T p₀, ite_eq_left_iff.mpr
                    (fun h ↦ absurd hp₀T h)]
              _ ≤ ∑ p ∈ T, ((s ::ₘ S').filter (fun r ↦ p ∈ r)).card := Finset.sum_le_sum hpt
          omega
        · rw [Multiset.filter_cons_of_neg S' hex]
          refine ih.trans (Finset.sum_le_sum (fun p _ ↦ ?_))
          exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.le_cons_self _ _))
    refine hle.trans (le_of_eq (Finset.sum_congr rfl (fun p _ ↦ ?_)))
    rw [vertexDegree_eq_card_filter]
  have hT_cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hT_cases with h0 | h1 | h2
  · -- `T = ∅`: pure convex!
    have hTe : T = ∅ := Finset.card_eq_zero.mp h0
    subst hTe
    have hPC : P = C := by simpa using hP
    subst hPC
    refine (hd.untangleR hconv hv hcard).mono_budget ?_
    have hpow : 1 ≤ 2 ^ (degSum ∅ S) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≤ 14 * 2 ^ (degSum ∅ S) := by omega
    calc d n = 1 * d n := (one_mul _).symm
      _ ≤ 14 * 2 ^ (degSum ∅ S) * d n := Nat.mul_le_mul_right _ h1
  · -- `T = {q}`: single point outside `C`!
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hS1 : S.card ≤ 1
    · refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
      rw [crossingFree_iff]; intro a ha b hb
      have hab : a = b := by
        have h1' := Multiset.cons_erase ha
        have hcard0 : (S.erase a).card = 0 := by
          have := congrArg Multiset.card h1'; rw [Multiset.card_cons] at this; omega
        have hnil : S.erase a = 0 := Multiset.card_eq_zero.mp hcard0
        rw [← h1', hnil] at hb; exact (Multiset.mem_singleton.mp hb).symm
      rw [hab]; exact not_segCross_self _
    have hn2 : 2 ≤ n := by omega
    have hdn : n / 2 ≤ d n := half_le_of_isConvexUntangleBoundR hd n
    have hdeg_q : degSum ({q} : Finset Point) S = vertexDegree S q := by
      rw [degSum_eq_sum, Finset.sum_singleton]
    refine (untangleR_one_point hconv hP hd hv hcard).mono_budget ?_
    rw [hdeg_q]
    by_cases hq0 : vertexDegree S q = 0
    · rw [hq0, zero_mul, add_zero, pow_zero, mul_one]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    · exact (fTTI_one_pt_le hn2 hdn (by omega)).trans (fTTI_le' d n (vertexDegree S q))
  · -- `T = {q, q'}` with `q ≠ q'`: split on `TTI` vs `TTO`!
    obtain ⟨q, q', hqq', rfl⟩ := Finset.card_eq_two.mp h2
    have hq_out : q ∉ convexHull ℝ (C : Set Point) := hT_out q (by simp)
    have hq'_out : q' ∉ convexHull ℝ (C : Set Point) := hT_out q' (by simp)
    have hP_ins : P = insert q (insert q' C) := by
      rw [hP, Finset.union_comm]; ext x; simp
    have hbud : 14 * 2 ^ (tSegCount ({q, q'} : Finset Point) S) * d n ≤
        14 * 2 ^ (degSum ({q, q'} : Finset Point) S) * d n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ht_le_deg))
    by_cases hTTO : Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point))
    · exact (thm_2OutsideR_TTO hconv hq_out hq'_out hqq' hTTO hP_ins hd hv hcard).mono_budget hbud
    · have hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp hTTO
      exact (thm_2OutsideR_TTI hconv hq_out hq'_out hqq' hTTI hP_ins hd hv hcard).mono_budget hbud

end Papers.arxiv_2307_00853
