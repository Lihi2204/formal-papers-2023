module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.RainbowTreeStep
public import Papers.arxiv_2303_04350.TreePolygonShaved

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perfect Rainbow Polygons and Improved Covering Trees (`arXiv:2303.04350`, Section 4)

This module proves the main theorems of Section 4 of Ahmad Biniaz, *"Improved Bounds for Covering
Paths and Trees in the Plane"* (`arXiv:2303.04350`):

* `better_covering_tree` (**Theorem 4**, `main.tex:476-479`): every
  planar point set `K` of size `k` in general position admits a noncrossing covering tree
  partitioned into `s ≤ ⌈3k/5⌉ + 2` pairwise noncrossing segments with total fork multiplicity
  `t ≤ ⌈k/5⌉`.
* `perfect_rainbow_polygon_bound` and `rainbowIndex_le` (**Theorem 3**,
  `main.tex:465-468`): every `k`-colored planar point set in general position admits a perfect
  rainbow polygon of size at most `⌈7k/5⌉ + 6`, hence `rainbowIndex k ≤ ⌈7k/5⌉ + 6`.
* Non-degenerate joint-hypothesis witness theorems on concrete planar configurations verifying
  non-vacuity of the main hypotheses.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Elementary Helpers for Rotations, Ceiling Arithmetic, and Small Cases -/

section RainbowHelpers

/-- Rotating by `-θ` is the pointwise inverse of `rot2 θ`. -/
private lemma rot2_neg_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot2 (-θ) (rot2 θ p) = p := by
  apply pt_ext
  · simp only [rot2_apply_zero, rot2_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination p 0 * Real.cos_sq_add_sin_sq θ
  · simp only [rot2_apply_zero, rot2_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination p 1 * Real.cos_sq_add_sin_sq θ

/-- Exact ceiling arithmetic for Section 4 (`main.tex:461`):
`2 * (⌈3k/5⌉₊ + 2) + ⌈k/5⌉₊ ≤ ⌈7k/5⌉₊ + 6` for every `k : ℕ`. -/
private lemma two_mul_ceil_three_fifths_add_ceil_fifth_le (k : ℕ) :
    2 * (⌈(3 * (k : ℝ)) / 5⌉₊ + 2) + ⌈(k : ℝ) / 5⌉₊ ≤ ⌈(7 * (k : ℝ)) / 5⌉₊ + 6 := by
  set q := k / 5
  set r := k % 5
  have hqr : k = 5 * q + r := (Nat.div_add_mod k 5).symm
  have hr_lt : r < 5 := Nat.mod_lt k (by omega)
  have hk_r : (k : ℝ) = 5 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr
  have h3 : ⌈(3 * (k : ℝ)) / 5⌉₊ ≤ 3 * q + (3 * r + 4) / 5 := by
    rw [Nat.ceil_le, hk_r]
    have hdiv : (3 * r + 4) / 5 * 5 ≥ 3 * r := by omega
    have hdivR : (3 * (r : ℝ)) ≤ (((3 * r + 4) / 5 : ℕ) : ℝ) * 5 := by exact_mod_cast hdiv
    push_cast; linarith
  have h1 : ⌈(k : ℝ) / 5⌉₊ ≤ q + (r + 4) / 5 := by
    rw [Nat.ceil_le, hk_r]
    have hdiv : (r + 4) / 5 * 5 ≥ r := by omega
    have hdivR : (r : ℝ) ≤ (((r + 4) / 5 : ℕ) : ℝ) * 5 := by exact_mod_cast hdiv
    push_cast; linarith
  have h7 : 7 * q + (7 * r + 4) / 5 ≤ ⌈(7 * (k : ℝ)) / 5⌉₊ := by
    by_contra hlt; push Not at hlt
    have hle : ⌈(7 * (k : ℝ)) / 5⌉₊ + 1 ≤ 7 * q + (7 * r + 4) / 5 := by omega
    have hup : (7 * (5 * (q : ℝ) + (r : ℝ))) / 5 ≤ (⌈(7 * (k : ℝ)) / 5⌉₊ : ℝ) := by
      rw [← hk_r]; exact Nat.le_ceil _
    have hremR : ((((7 * r + 4) / 5 : ℕ) : ℝ) - 1) * 5 < 7 * (r : ℝ) := by
      have : ((7 * r + 4) / 5) * 5 < 7 * r + 5 := by omega
      have hR : (((7 * r + 4) / 5 : ℕ) : ℝ) * 5 < 7 * (r : ℝ) + 5 := by exact_mod_cast this
      linarith
    have hleR : (⌈(7 * (k : ℝ)) / 5⌉₊ : ℝ) + 1 ≤ 7 * (q : ℝ) + ((7 * r + 4) / 5 : ℕ) := by
      exact_mod_cast hle
    linarith
  have hmod_ineq : 2 * ((3 * r + 4) / 5) + (r + 4) / 5 ≤ (7 * r + 4) / 5 + 2 := by omega
  omega

/-- If a noncrossing geometric tree `T` contains three non-collinear points in `T.pointSet`, then
every segment partition `M` of `T` has at least `2` segments. -/
private lemma two_le_segPartition_of_noncollinear {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    (h3 : ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ T.pointSet ∧ p₂ ∈ T.pointSet ∧ p₃ ∈ T.pointSet ∧ orient2 p₁ p₂ p₃ ≠ 0) :
    2 ≤ s := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hor⟩ := h3
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  have hcol_seg : ∀ a b : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ segment ℝ a b → p₂ ∈ segment ℝ a b → p₃ ∈ segment ℝ a b → False := by
    intro a b h1 h2 h3'
    rcases h1 with ⟨s₁, t₁, _, _, hst₁, rfl⟩
    rcases h2 with ⟨s₂, t₂, _, _, hst₂, rfl⟩
    rcases h3' with ⟨s₃, t₃, _, _, hst₃, rfl⟩
    apply hor
    simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show s₁ = 1 - t₁ by linarith, show s₂ = 1 - t₂ by linarith, show s₃ = 1 - t₃ by linarith]
    ring
  by_contra hlt; push Not at hlt
  have hs_cases : s = 0 ∨ s = 1 := by omega
  rcases hs_cases with rfl | rfl
  · -- `s = 0`: `T` has no edges, so all vertices coincide (contradicting `p₁ ≠ p₂`):
    have hno_edge : ∀ u v : V, ¬ T.graph.Adj u v := fun u v huv ↦ by
      obtain ⟨i, _, _⟩ := hM_raw.2.1 s(u, v) ((SimpleGraph.mem_edgeSet ..).mpr huv)
      exact Fin.elim0 i
    have hpos_of : ∀ z ∈ T.pointSet, ∃ v : V, T.pos v = z := by
      intro z hz
      rw [GeometricTree.mem_pointSet_iff] at hz
      rcases hz with ⟨v, rfl⟩ | ⟨u, v, huv, _⟩
      · exact ⟨v, rfl⟩
      · exact (hno_edge u v huv).elim
    obtain ⟨v₁, hv₁⟩ := hpos_of p₁ hp₁
    obtain ⟨v₂, hv₂⟩ := hpos_of p₂ hp₂
    obtain ⟨walk⟩ := hnc_raw.1.connected v₁ v₂
    have hv12 : v₁ = v₂ := by
      cases walk with
      | nil => rfl
      | cons h _ => exact (hno_edge _ _ h).elim
    rw [← hv₁, ← hv₂, hv12] at hor
    exact hor (by simp)
  · -- `s = 1`: every edge lies in `M 0`, so `T.pointSet ⊆ segment (M 0).startV (M 0).endV`!
    set a := T.pos (M 0).startV
    set b := T.pos (M 0).endV
    have hsub_all : T.pointSet ⊆ segment ℝ a b := by
      have hne_e : ∃ u v : V, T.graph.Adj u v := by
        obtain ⟨e, he⟩ := (hM_raw.1 0).2.2.1
        induction e using Sym2.ind with
        | _ u v => exact ⟨u, v, (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 0).2.1 he)⟩
      have hedge_sub : ∀ u v : V, T.graph.Adj u v → segment ℝ (T.pos u) (T.pos v) ⊆ segment ℝ a b :=
        fun u v huv ↦ by
          obtain ⟨i, hi, _⟩ := hM_raw.2.1 s(u, v) ((SimpleGraph.mem_edgeSet ..).mpr huv)
          have hi0 : i = 0 := Subsingleton.elim i 0
          rw [hi0] at hi
          rw [← (hM_raw.1 0).2.2.2]
          intro z hz
          exact Set.mem_iUnion₂.mpr ⟨s(u, v), hi, by simpa [GeometricTree.sym2Segment_mk] using hz⟩
      intro z hz
      rw [GeometricTree.mem_pointSet_iff] at hz
      rcases hz with ⟨v, rfl⟩ | ⟨u, w, huw, hzuw⟩
      · obtain ⟨u₀, v₀, huv₀⟩ := hne_e
        have ⟨w, hvw⟩ : ∃ w : V, T.graph.Adj v w := by
          have hv_other : ∃ x : V, x ≠ v := by
            by_cases h : u₀ = v
            · exact ⟨v₀, h ▸ huv₀.ne'⟩
            · exact ⟨u₀, h⟩
          obtain ⟨x, hxv⟩ := hv_other
          obtain ⟨walk⟩ := hnc_raw.1.connected v x
          cases walk with
          | nil => exact (hxv rfl).elim
          | cons h _ => exact ⟨_, h⟩
        exact hedge_sub v w hvw (left_mem_segment ℝ _ _)
      · exact hedge_sub u w huw hzuw
    exact hcol_seg a b (hsub_all hp₁) (hsub_all hp₂) (hsub_all hp₃)

/-- Small `4`-vertex simple polygon enclosing `c` in its open interior while staying completely
inside `Metric.closedBall c r` (`0 < r`), constructed via `tree_enclosing_polygon_thickening` on
an orthogonal `2`-segment L-shaped tree centered at `c`. -/
private lemma exists_small_enclosing_quad (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      poly.IsSimple ℝ ∧ c ∈ polygonInterior poly ∧
      polygonClosure poly ⊆ Metric.closedBall c r := by
  classical
  set d := r / 4
  have hd : 0 < d := by positivity
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![c, c + mkPt d 0, c + mkPt 0 d]
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2))
  have hadj_iff : ∀ u v : Fin 3,
      G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    intro u v
    simp only [G, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  let T : GeometricTree (Fin 3) := ⟨G, pos⟩
  have hpos0 : T.pos 0 = c := rfl
  have hpos1 : T.pos 1 = c + mkPt d 0 := rfl
  have hpos2 : T.pos 2 = c + mkPt 0 d := rfl
  have h01 : T.graph.Adj 0 1 := (hadj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h02 : T.graph.Adj 0 2 := (hadj_iff 0 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hpos_inj : Function.Injective T.pos := by
    intro u v hEq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    fin_cases u <;> fin_cases v <;> first
      | rfl
      | (exfalso; simp [T, pos] at h0; linarith)
      | (exfalso; simp [T, pos] at h1; linarith)
  have hG_tree : T.graph.IsTree := by
    refine ⟨⟨fun u v ↦ ?_⟩, fun u p hp ↦ ?_⟩
    · have h0 : ∀ w : Fin 3, T.graph.Reachable w 0 := fun w ↦ by
        fin_cases w
        · exact SimpleGraph.Reachable.refl _
        · exact h01.symm.reachable
        · exact h02.symm.reachable
      exact (h0 u).trans (h0 v).symm
    · have hlen := hp.three_le_length
      have hnd := hp.support_nodup
      have hcard := hnd.length_le_card
      rw [Fintype.card_fin] at hcard
      have : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
      -- `p.support.tail` has length `p.length ≥ 3` and is Nodup!
      -- Wait: `hp.support_nodup` is `p.support.tail.Nodup`!
      have htail_len : p.support.tail.length = p.length := by
        rw [List.length_tail, this]; omega
      have htail_le : p.support.tail.length ≤ 3 := by
        have h1 := hp.support_nodup.length_le_card
        simpa using h1
      -- So `p.length = 3`, meaning `p` visits all 3 vertices in a triangle `0—1—2—0`, impossible
      -- since `¬ T.graph.Adj 1 2`!
      have hlen3 : p.length = 3 := by omega
      cases p with
      | nil => simp at hlen3
      | @cons u v1 _ h1 w1 =>
        cases w1 with
        | nil => simp at hlen3
        | @cons _ v2 _ h2 w2 =>
          cases w2 with
          | nil => simp at hlen3
          | @cons _ v3 _ h3 w3 =>
            cases w3 with
            | nil =>
              rw [hadj_iff] at h1 h2 h3
              fin_cases u <;> fin_cases v1 <;> fin_cases v2 <;> simp_all
            | cons _ _ => simp at hlen3
  have hnc : T.IsNoncrossing := by
    rw [GeometricTree.isNoncrossing_iff]
    refine ⟨hG_tree, hpos_inj, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ ?_⟩
    rw [segmentsNoncrossing_iff]
    have h1' := (hadj_iff u₁ v₁).mp h1
    have h2' := (hadj_iff u₂ v₂).mp h2
    -- The only two distinct undirected edges of `T` are `s(0, 1)` and `s(0, 2)`:
    have hseg_inter : ∀ z ∈ segment ℝ (T.pos 0) (T.pos 1) ∩ segment ℝ (T.pos 0) (T.pos 2),
        z = T.pos 0 := by
      rintro z ⟨⟨s₁, t₁, _, ht₁, hst₁, h1eq⟩, ⟨s₂, t₂, _, ht₂, hst₂, h2eq⟩⟩
      have hz0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (h1eq.trans h2eq.symm)
      have hz1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (h1eq.trans h2eq.symm)
      simp only [hpos0, hpos1, hpos2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPt_zero, mkPt_one, add_zero] at hz0 hz1
      have ht1_0 : t₁ = 0 := by
        have hrel : t₁ * d = 0 := by linear_combination hz0 - c 0 * hst₁ + c 0 * hst₂
        exact (mul_eq_zero.mp hrel).resolve_right hd.ne'
      have hs1_1 : s₁ = 1 := by linarith
      rw [← h1eq, hs1_1, ht1_0, one_smul, zero_smul, add_zero]
    rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact (hne rfl).elim
      | exact (hne Sym2.eq_swap).elim
      | (intro z ⟨hz1, hz2⟩
         have hz0 : z = T.pos 0 := hseg_inter z ⟨by simpa [segment_symm] using hz1,
           by simpa [segment_symm] using hz2⟩
         simp [hz0])
      | (intro z ⟨hz1, hz2⟩
         have hz0 : z = T.pos 0 := hseg_inter z ⟨by simpa [segment_symm] using hz2,
           by simpa [segment_symm] using hz1⟩
         simp [hz0])
  let M : Fin 2 → TreeSegment (Fin 3) :=
    ![⟨0, 1, {s(0, 1)}⟩, ⟨0, 2, {s(0, 2)}⟩]
  have hM : IsSegmentPartition T M := by
    rw [isSegmentPartition_iff]
    refine ⟨fun i ↦ ?_, fun e he ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · refine ⟨by decide, fun e he ↦ ?_, ⟨s(0, 1), rfl⟩, ?_⟩
        · dsimp [M] at he; rw [Set.mem_singleton_iff] at he; rw [he]
          exact (SimpleGraph.mem_edgeSet ..).mpr h01
        · simp [M, GeometricTree.sym2Segment_mk]
      · refine ⟨by decide, fun e he ↦ ?_, ⟨s(0, 2), rfl⟩, ?_⟩
        · dsimp [M] at he; rw [Set.mem_singleton_iff] at he; rw [he]
          exact (SimpleGraph.mem_edgeSet ..).mpr h02
        · simp [M, GeometricTree.sym2Segment_mk]
    · induction e using Sym2.ind with
      | _ u v =>
        have huv := (hadj_iff u v).mp ((SimpleGraph.mem_edgeSet ..).mp he)
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl, fun j hj ↦ by fin_cases j <;> simp [M] at hj ⊢⟩
        · exact ⟨0, by simp [M, Sym2.eq_swap],
            fun j hj ↦ by fin_cases j <;> simp [M] at hj ⊢⟩
        · exact ⟨1, rfl, fun j hj ↦ by fin_cases j <;> simp [M] at hj ⊢⟩
        · exact ⟨1, by simp [M, Sym2.eq_swap],
            fun j hj ↦ by fin_cases j <;> simp [M] at hj ⊢⟩
    · have hop_disj : openSegment ℝ (T.pos 0) (T.pos 1) ∩ openSegment ℝ (T.pos 0) (T.pos 2) =
      ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨s₁, t₁, _, ht₁, hst₁, h1eq⟩, ⟨s₂, t₂, _, ht₂, hst₂, h2eq⟩⟩
        have hz0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (h1eq.trans h2eq.symm)
        simp only [hpos0, hpos1, hpos2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mkPt_zero, add_zero] at hz0
        have hrel : t₁ * d = 0 := by linear_combination hz0 - c 0 * hst₁ + c 0 * hst₂
        have : t₁ = 0 := (mul_eq_zero.mp hrel).resolve_right hd.ne'
        linarith
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hop_disj
      · rw [Set.inter_comm]; exact hop_disj
      · exact (hij rfl).elim
  have h3_noncol : ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ T.pointSet ∧ p₂ ∈ T.pointSet ∧ p₃ ∈ T.pointSet ∧ orient2 p₁ p₂ p₃ ≠ 0 := by
    refine ⟨T.pos 0, T.pos 1, T.pos 2, T.pos_mem_pointSet 0, T.pos_mem_pointSet 1,
      T.pos_mem_pointSet 2, ?_⟩
    have hor : orient2 (T.pos 0) (T.pos 1) (T.pos 2) = d * d := by
      simp only [orient2_eq, hpos0, hpos1, hpos2, PiLp.add_apply, mkPt_zero, mkPt_one]; ring
    rw [hor]; exact mul_ne_zero hd.ne' hd.ne'
  have hmin : IsMinimalSegmentPartition T M := by
    rw [isMinimalSegmentPartition_iff]
    refine ⟨hM, fun s' hs' M' hM' ↦ ?_⟩
    have h2 := two_le_segPartition_of_noncollinear hnc hM' h3_noncol
    omega
  have htf0 : totalForkMultiplicity T M = 0 := by
    rw [totalForkMultiplicity_eq_sum]
    refine Finset.sum_eq_zero fun v _ ↦ forkMultiplicity_eq_zero fun hf ↦ ?_
    rcases (isFork_iff T M v).mp hf with ⟨i, hv_op, _⟩
    fin_cases i
    · exact noncrossing_pos_notMem_openSegment hnc h01 hv_op
    · exact noncrossing_pos_notMem_openSegment hnc h02 hv_op
  obtain ⟨poly', hsimple', hencl', hclos'⟩ :=
    tree_enclosing_polygon_thickening hnc hmin le_rfl (R := d) hd
  have hsz : 2 * 2 + totalForkMultiplicity T M = 4 := by rw [htf0]
  generalize hm_eq : 2 * 2 + totalForkMultiplicity T M = m_sz at poly' hsimple' hencl' hclos' hsz
  subst hsz
  refine ⟨poly', hsimple', hencl' (hpos0 ▸ T.pos_mem_pointSet 0), ?_⟩
  · intro z hz
    obtain ⟨y, hyT, hzy⟩ := mem_closedThickening_iff.mp (hclos' hz)
    have hy_norm : ‖y - c‖ ≤ d := by
      have hseg_le : ∀ {u v : Fin 3}, ‖T.pos u - c‖ ≤ d → ‖T.pos v - c‖ ≤ d →
          y ∈ segment ℝ (T.pos u) (T.pos v) → ‖y - c‖ ≤ d := by
        rintro u v hu hv ⟨a, b, ha, hb, hab, rfl⟩
        have hsplit : a • T.pos u + b • T.pos v - c = a • (T.pos u - c) + b • (T.pos v - c) := by
          calc _ = a • T.pos u + b • T.pos v - (a + b) • c := by rw [hab, one_smul]
            _ = _ := by module
        rw [hsplit]
        calc ‖a • (T.pos u - c) + b • (T.pos v - c)‖
            ≤ ‖a • (T.pos u - c)‖ + ‖b • (T.pos v - c)‖ := norm_add_le _ _
          _ = a * ‖T.pos u - c‖ + b * ‖T.pos v - c‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * d + b * d :=
              add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
          _ = d := by linear_combination d * hab
      have hvert_le : ∀ u : Fin 3, ‖T.pos u - c‖ ≤ d := fun u ↦ by
        fin_cases u
        · change ‖T.pos 0 - c‖ ≤ d; rw [hpos0, sub_self, norm_zero]; exact hd.le
        · change ‖T.pos 1 - c‖ ≤ d; rw [hpos1, add_sub_cancel_left]
          have hsq : ‖mkPt d 0‖ ^ 2 = d ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]
          nlinarith [norm_nonneg (mkPt d 0), hd]
        · change ‖T.pos 2 - c‖ ≤ d; rw [hpos2, add_sub_cancel_left]
          have hsq : ‖mkPt 0 d‖ ^ 2 = d ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]
          nlinarith [norm_nonneg (mkPt 0 d), hd]
      rw [GeometricTree.mem_pointSet_iff] at hyT
      rcases hyT with ⟨u, rfl⟩ | ⟨u, v, _, hy_seg⟩
      · exact hvert_le u
      · exact hseg_le (hvert_le u) (hvert_le v) hy_seg
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖z - c‖ ≤ ‖z - y‖ + ‖y - c‖ := by
      have : z - c = (z - y) + (y - c) := by abel
      rw [this]; exact norm_add_le _ _
    dsimp only [d] at hzy hy_norm hd
    linarith only [htri, hzy, hy_norm, hd]

end RainbowHelpers

/-! ### Theorem 4 (`better_covering_tree`) and Theorem 3 (`perfect_rainbow_polygon_bound`) -/

section MainTheorems

/-- **Theorem 4 (`\label{tree-polygon-thr}`, `main.tex:476-479`)**:
Let `K` be a finite set of `k = K.card` points in the plane in general position. Then there exists
a noncrossing geometric covering tree `T` for `K` partitioned into `s ≤ ⌈3k/5⌉ + 2` pairwise
noncrossing segments with total fork multiplicity `totalForkMultiplicity T M ≤ ⌈k/5⌉`. -/
theorem better_covering_tree {K : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition K) :
    ∃ (e s : ℕ) (T : GeometricTree (Fin (e + 1))) (M : Fin s → TreeSegment (Fin (e + 1))),
      T.IsNoncrossing ∧ IsSegmentPartition T M ∧ T.Covers K ∧
      s ≤ ⌈(3 * (K.card : ℝ)) / 5⌉₊ + 2 ∧
      totalForkMultiplicity T M ≤ ⌈(K.card : ℝ) / 5⌉₊ := by
  classical
  by_cases hk2 : 2 ≤ K.card
  · obtain ⟨θ, _, hdx⟩ := exists_rot2_distinctX K
    let e_rot := rot2 θ
    let K' : Finset (EuclideanSpace ℝ (Fin 2)) := K.image e_rot
    have hgen' : InGeneralPosition K' := inGeneralPosition_image_equiv e_rot hgen
    have hcard' : K'.card = K.card := Finset.card_image_of_injective K e_rot.injective
    obtain ⟨e, s, T', M', _, _, hnc', hM', hcov', hs', ht', _, _, _, _, _, _, _, _, _, _⟩ :=
      better_covering_tree_scan hgen' hdx (Finset.Subset.refl K') (hcard' ▸ hk2)
    let T : GeometricTree (Fin (e + 1)) := T'.map (rot2 (-θ))
    have hnc : T.IsNoncrossing :=
      hnc'.map_affine (rot2 (-θ)).toAffineEquiv.toAffineMap (rot2 (-θ)).injective
    have hM : IsSegmentPartition T M' := (isSegmentPartition_map_rot2 (-θ)).mpr hM'
    have htf : totalForkMultiplicity T M' = totalForkMultiplicity T' M' :=
      totalForkMultiplicity_map_rot2 hM' (-θ)
    have hcov : T.Covers K := by
      rw [GeometricTree.covers_iff]
      intro z hz
      have hz' : e_rot z ∈ T'.pointSet :=
        (GeometricTree.covers_iff T' K').mp hcov' (Finset.mem_image_of_mem e_rot hz)
      have hpt : T.pointSet = rot2 (-θ) '' T'.pointSet :=
        GeometricTree.pointSet_map_affine (rot2 (-θ)).toAffineEquiv.toAffineMap T'
      rw [hpt]
      exact ⟨e_rot z, hz', rot2_neg_apply θ z⟩
    exact ⟨e, s, T, M', hnc, hM, hcov, hcard' ▸ hs', htf ▸ hcard' ▸ ht'⟩
  · push Not at hk2
    have hcases : K.card = 0 ∨ K.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hKe : K = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨0, 0, GeometricTree.singleton 0, Fin.elim0,
        GeometricTree.isNoncrossing_singleton 0, ?_, ?_, by omega, ?_⟩
      · rw [isSegmentPartition_iff]
        refine ⟨fun i ↦ Fin.elim0 i, fun e he ↦ ?_, fun i ↦ Fin.elim0 i⟩
        induction e using Sym2.ind with
        | _ u v => exact (SimpleGraph.Adj.ne ((SimpleGraph.mem_edgeSet ..).mp he)
            (Fin.ext (by omega))).elim
      · rw [GeometricTree.covers_iff, hKe]; simp
      · rw [totalForkMultiplicity_eq_sum]
        have hzero : ∀ v : Fin 1, forkMultiplicity (GeometricTree.singleton 0) Fin.elim0 v = 0 :=
          fun v ↦ forkMultiplicity_eq_zero fun hf ↦ by
            rcases (isFork_iff ..).mp hf with ⟨i, _⟩; exact Fin.elim0 i
        simp [hzero]
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨0, 0, GeometricTree.singleton p, Fin.elim0,
        GeometricTree.isNoncrossing_singleton p, ?_, ?_, by omega, ?_⟩
      · rw [isSegmentPartition_iff]
        refine ⟨fun i ↦ Fin.elim0 i, fun e he ↦ ?_, fun i ↦ Fin.elim0 i⟩
        induction e using Sym2.ind with
        | _ u v => exact (SimpleGraph.Adj.ne ((SimpleGraph.mem_edgeSet ..).mp he)
            (Fin.ext (by omega))).elim
      · rw [GeometricTree.covers_iff, GeometricTree.pointSet_singleton]; simp
      · rw [totalForkMultiplicity_eq_sum]
        have hzero : ∀ v : Fin 1, forkMultiplicity (GeometricTree.singleton p) Fin.elim0 v = 0 :=
          fun v ↦ forkMultiplicity_eq_zero fun hf ↦ by
            rcases (isFork_iff ..).mp hf with ⟨i, _⟩; exact Fin.elim0 i
        simp [hzero]

/-- **Theorem 3 (`\label{polygon-thr}`, `main.tex:465-468`)**:
Every `k`-colored planar point set `(P, color)` in general position (with every color occurring in
`P`) admits a perfect rainbow polygon of size at most `⌈7k/5⌉ + 6`. -/
theorem perfect_rainbow_polygon_bound {k : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (color : EuclideanSpace ℝ (Fin 2) → Fin k)
    (hgen : InGeneralPosition P) (hcol : ∀ c : Fin k, ∃ p ∈ P, color p = c) :
    ∃ m ≤ ⌈(7 * (k : ℝ)) / 5⌉₊ + 6,
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m,
        IsPerfectRainbowPolygon P color poly := by
  classical
  by_cases hk2 : 2 ≤ k
  · -- Rotate `P` so all points have distinct `x`-coordinates:
    obtain ⟨θ, _, hdx⟩ := exists_rot2_distinctX P
    let e_rot := rot2 θ
    let P' : Finset (EuclideanSpace ℝ (Fin 2)) := P.image e_rot
    let color' : EuclideanSpace ℝ (Fin 2) → Fin k := fun z ↦ color (e_rot.symm z)
    have hgen' : InGeneralPosition P' := inGeneralPosition_image_equiv e_rot hgen
    have hcol' : ∀ c : Fin k, ∃ p ∈ P', color' p = c := fun c ↦ by
      obtain ⟨p, hp, hpc⟩ := hcol c
      exact ⟨e_rot p, Finset.mem_image_of_mem e_rot hp, by simp [color', hpc]⟩
    -- Pick one representative point `pick c ∈ P'` for each color `c : Fin k`:
    choose pick hpick_P' hpick_col using hcol'
    have hpick_inj : Function.Injective pick := fun c₁ c₂ hEq ↦ by
      have := congrArg color' hEq
      rwa [hpick_col c₁, hpick_col c₂] at this
    let K' : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image pick
    have hK'P' : K' ⊆ P' := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
      exact hpick_P' c
    have hK'_card : K'.card = k := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
    -- Run the Section 4 scan on `(P', K')`:
    obtain ⟨e, s, T, M, B, v_right, hnc, hM, hcov, hs_ub, ht_ub, h3_noncol, hright, hB_ne_right,
      hF_no_vert, hB_struct, hB_disj, hB_leafK, hB_noK, hB_noncol, hF_only_B⟩ :=
      better_covering_tree_scan hgen' hdx hK'P' (hK'_card ▸ hk2)
    -- Pass to a minimal segment partition `M'` of `T` (which has `2 ≤ s'` and `2 s' + t' ≤ 2 s +
    -- t`):
    obtain ⟨s', M', hmin', _, h2st_le⟩ := exists_minimalSegmentPartition hnc hM
    have hs'2 : 2 ≤ s' :=
      two_le_segPartition_of_noncollinear hnc ((isMinimalSegmentPartition_iff T M').mp hmin').1
        h3_noncol
    have hright_not_B : ∀ p ∈ B, T.pos v_right ∉ segment ℝ (T.pos p.1) (T.pos p.2) := by
      intro p hp hm
      have h1 : (T.pos p.1) 0 < (T.pos v_right) 0 := hright p.1 (hB_ne_right p hp).1
      have h2 : (T.pos p.2) 0 < (T.pos v_right) 0 := hright p.2 (hB_ne_right p hp).2
      rcases hm with ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, one_mul, zero_add] at hx; linarith
      · have hlt : a * (T.pos p.1) 0 + b * (T.pos p.2) 0 <
            a * (T.pos v_right) 0 + b * (T.pos v_right) 0 :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha_pos)
            (mul_le_mul_of_nonneg_left h2.le hb)
        have hsum : a * (T.pos v_right) 0 + b * (T.pos v_right) 0 = (T.pos v_right) 0 := by
          linear_combination (T.pos v_right) 0 * hab
        linarith
    let spec : ShavedLegSpec T B K' (P' \ K') :=
      { hB_struct := hB_struct
        hB_disj := hB_disj
        hB_leafK := hB_leafK
        hB_noK := hB_noK
        hB_noncol := hB_noncol
        hF_no_vert := hF_no_vert
        hF_only_B := hF_only_B
        hKF_disj := Finset.disjoint_sdiff }
    obtain ⟨poly', hsimple', hencl', havoid'⟩ :=
      tree_enclosing_polygon_avoiding hnc hmin' hs'2 spec hcov hright hright_not_B
    -- Bound the polygon size `2 * s' + t' ≤ ⌈7k/5⌉₊ + 6`:
    have hsize : 2 * s' + totalForkMultiplicity T M' ≤ ⌈(7 * (k : ℝ)) / 5⌉₊ + 6 := by
      rw [hK'_card] at hs_ub ht_ub
      have h1 : 2 * s + totalForkMultiplicity T M ≤
          2 * (⌈(3 * (k : ℝ)) / 5⌉₊ + 2) + ⌈(k : ℝ) / 5⌉₊ := by omega
      exact (h2st_le.trans h1).trans (two_mul_ceil_three_fifths_add_ceil_fifth_le k)
    -- Rotate `poly'` back to original coordinates:
    let f := e_rot.symm
    let poly := poly'.map f.toAffineEquiv.toAffineMap
    have hbd_eq : poly.boundary ℝ = f '' poly'.boundary ℝ :=
      Polygon.boundary_map f.toAffineEquiv.toAffineMap poly'
    have hclos_eq : polygonClosure poly = f '' polygonClosure poly' := by
      rw [polygonClosure_eq, polygonClosure_eq, hbd_eq, image_filledHull_linearIsometryEquiv f]
    refine ⟨2 * s' + totalForkMultiplicity T M', hsize, poly, ?_⟩
    rw [isPerfectRainbowPolygon_iff]
    refine ⟨(Polygon.isSimple_map_iff f.injective).mpr hsimple', fun c ↦ ?_⟩
    refine ⟨f (pick c), ⟨?_, hpick_col c, ?_⟩, fun q ⟨hqP, hq_col, hq_clos⟩ ↦ ?_⟩
    · rcases Finset.mem_image.mp (hpick_P' c) with ⟨p₀, hp₀, hp₀_eq⟩
      rw [← hp₀_eq]; simpa [f] using hp₀
    · rw [hclos_eq]
      refine ⟨pick c, ?_, rfl⟩
      have hmem_int : pick c ∈ polygonInterior poly' :=
        hencl' (Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_univ c)))
      rw [polygonInterior_eq] at hmem_int
      rw [polygonClosure_eq]
      exact hmem_int.1
    · rw [hclos_eq] at hq_clos
      rcases hq_clos with ⟨q', hq'_clos, hq'_eq⟩
      have hq'_is : q' = e_rot q := by rw [← hq'_eq]; exact (e_rot.apply_symm_apply q').symm
      have hq'_P' : e_rot q ∈ P' := Finset.mem_image_of_mem e_rot hqP
      have hq'_K' : e_rot q ∈ K' := by
        by_contra hnot
        exact havoid' (e_rot q) (Finset.mem_sdiff.mpr ⟨hq'_P', hnot⟩) (hq'_is ▸ hq'_clos)
      rcases Finset.mem_image.mp hq'_K' with ⟨c', _, hc'_eq⟩
      have hc' : c' = c := by
        have h1 : color' (pick c') = color' (e_rot q) := congrArg color' hc'_eq
        rw [hpick_col c'] at h1
        have h2 : color' (e_rot q) = c := by simp [color', hq_col]
        exact h1.trans h2
      rw [hc'] at hc'_eq
      calc q = f (e_rot q) := (e_rot.symm_apply_apply q).symm
        _ = f (pick c) := congrArg f hc'_eq.symm
  · push Not at hk2
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · obtain ⟨poly, hsimple, _, _⟩ := exists_small_enclosing_quad (0 : EuclideanSpace ℝ (Fin 2))
        zero_lt_one
      refine ⟨4, by norm_num, poly, ?_⟩
      rw [isPerfectRainbowPolygon_iff]
      exact ⟨hsimple, fun c ↦ Fin.elim0 c⟩
    · obtain ⟨p₀, hp₀P, hp₀_col⟩ := hcol 0
      let rest : Finset (EuclideanSpace ℝ (Fin 2)) := P.erase p₀
      have ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ rest, r < ‖q - p₀‖ := by
        by_cases hne : rest.Nonempty
        · obtain ⟨q₀, hq₀, hq₀_min⟩ := Finset.exists_min_image rest (fun q ↦ ‖q - p₀‖) hne
          have hq₀_ne : q₀ ≠ p₀ := (Finset.mem_erase.mp hq₀).1
          have hpos : 0 < ‖q₀ - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq₀_ne)
          exact ⟨‖q₀ - p₀‖ / 2, by linarith, fun q hq ↦ by linarith [hq₀_min q hq]⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨1, zero_lt_one, fun q hq ↦ by rw [hne] at hq; simp at hq⟩
      obtain ⟨poly, hsimple, hp₀_int, hclos_ball⟩ := exists_small_enclosing_quad p₀ hr_pos
      refine ⟨4, by omega, poly, ?_⟩
      rw [isPerfectRainbowPolygon_iff]
      refine ⟨hsimple, fun c ↦ ?_⟩
      have hc0 : c = 0 := Subsingleton.elim c 0
      subst hc0
      refine ⟨p₀, ⟨hp₀P, hp₀_col, ?_⟩, fun q ⟨hqP, _, hq_clos⟩ ↦ ?_⟩
      · rw [polygonInterior_eq] at hp₀_int
        rw [polygonClosure_eq]
        exact hp₀_int.1
      · by_contra hne
        have hq_rest : q ∈ rest := Finset.mem_erase.mpr ⟨hne, hqP⟩
        have h1 : ‖q - p₀‖ ≤ r := by
          have := hclos_ball hq_clos
          rwa [Metric.mem_closedBall, dist_eq_norm] at this
        linarith [hr_lt q hq_rest]

/-- **Rainbow Index Bound (`\label{polygon-thr}`, `main.tex:467`)**:
For every `k : ℕ`, `rainbowIndex k ≤ ⌈7k/5⌉ + 6`. -/
theorem rainbowIndex_le (k : ℕ) :
    rainbowIndex k ≤ ⌈(7 * (k : ℝ)) / 5⌉₊ + 6 :=
  rainbowIndex_le_of_forall fun _ color hgen hcol ↦
    perfect_rainbow_polygon_bound color hgen hcol

end MainTheorems

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonDegenerateWitnesses

/-- Unconditional non-degenerate witness for `InGeneralPosition`, `DistinctX`, and `3`-colored
surjectivity on a concrete `5`-point planar configuration on the parabola `y = x^2`
(`{(0,0), (1,1), (2,4), (3,9), (4,16)}`), demonstrating joint non-vacuity of the hypotheses of
Theorems 1–4. -/
theorem nondegenerate_rainbow_input_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (color : EuclideanSpace ℝ (Fin 2) → Fin 3),
      P.card = 5 ∧ InGeneralPosition P ∧ DistinctX P ∧
      (∀ c : Fin 3, ∃ p ∈ P, color p = c) := by
  classical
  let pts : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ mkPt (i.1 : ℝ) ((i.1 : ℝ) ^ 2)
  have hpts_inj : Function.Injective pts := fun i j hEq ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    simp only [pts, mkPt_zero] at h0
    exact Fin.ext (by exact_mod_cast h0)
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image pts
  let color : EuclideanSpace ℝ (Fin 2) → Fin 3 := fun p ↦
    if p = pts 0 then 0 else if p = pts 1 then 1 else 2
  refine ⟨P, color, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
  · rw [inGeneralPosition_iff_orient2_ne_zero]
    intro a ha b hb c hc hab hac hbc
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨l, _, rfl⟩
    have hij : (i.1 : ℝ) ≠ (j.1 : ℝ) := fun h ↦ hab (congrArg pts (Fin.ext (by exact_mod_cast h)))
    have hil : (i.1 : ℝ) ≠ (l.1 : ℝ) := fun h ↦ hac (congrArg pts (Fin.ext (by exact_mod_cast h)))
    have hjl : (j.1 : ℝ) ≠ (l.1 : ℝ) := fun h ↦ hbc (congrArg pts (Fin.ext (by exact_mod_cast h)))
    have hvan : orient2 (pts i) (pts j) (pts l) =
        ((j.1 : ℝ) - (i.1 : ℝ)) * ((l.1 : ℝ) - (i.1 : ℝ)) * ((l.1 : ℝ) - (j.1 : ℝ)) := by
      simp only [orient2_eq, pts, mkPt_zero, mkPt_one]; ring
    rw [hvan]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hil.symm))
      (sub_ne_zero.mpr hjl.symm)
  · rw [distinctX_iff]
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    intro h0
    simp only [pts, mkPt_zero] at h0
    exact hab (congrArg pts (Fin.ext (by exact_mod_cast h0)))
  · intro c
    fin_cases c
    · exact ⟨pts 0, Finset.mem_image_of_mem pts (Finset.mem_univ 0), by simp [color]⟩
    · refine ⟨pts 1, Finset.mem_image_of_mem pts (Finset.mem_univ 1), ?_⟩
      have h10 : pts 1 ≠ pts 0 := fun h ↦ absurd (hpts_inj h) (by decide)
      simp [color, h10]
    · refine ⟨pts 2, Finset.mem_image_of_mem pts (Finset.mem_univ 2), ?_⟩
      have h20 : pts 2 ≠ pts 0 := fun h ↦ absurd (hpts_inj h) (by decide)
      have h21 : pts 2 ≠ pts 1 := fun h ↦ absurd (hpts_inj h) (by decide)
      simp [color, h20, h21]

/-- Unconditional non-degenerate witness for **Theorem 3** and **Theorem 4** on the concrete
`5`-point `3`-colored parabola configuration from `nondegenerate_rainbow_input_witness`. -/
theorem nondegenerate_rainbow_polygon_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (color : EuclideanSpace ℝ (Fin 2) → Fin 3)
      (m : ℕ) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m),
      P.card = 5 ∧ m ≤ 11 ∧ IsPerfectRainbowPolygon P color poly := by
  obtain ⟨P, color, hcard, hgen, _, hcol⟩ := nondegenerate_rainbow_input_witness
  obtain ⟨m, hm, poly, hpr⟩ := perfect_rainbow_polygon_bound color hgen hcol
  have hm11 : m ≤ 11 := by
    have hceil : ⌈(7 * ((3 : ℕ) : ℝ)) / 5⌉₊ ≤ 5 := by rw [Nat.ceil_le]; norm_num
    omega
  exact ⟨P, color, m, poly, hcard, hm11, hpr⟩

end NonDegenerateWitnesses

end Papers.arxiv_2303_04350
