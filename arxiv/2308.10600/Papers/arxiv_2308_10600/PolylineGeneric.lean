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

public import Papers.arxiv_2308_10600.PolylineDetour

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Generic Near-Point Setup and Crossing-Ball Isolation for Multi-Path RAC Extension

Provides the generic geometric perturbation and global crossing-ball isolation setup used by
`PolylineExtension.lean` to prove the repaired simultaneous multi-path version of Lemma 2
(`lemma:polyline_construction`, `main.tex:402`) of arXiv:2308.10600.

## Main definitions

* `lineInter`: intersection point of two non-parallel affine lines.
* `crossParam`: parameter along `(a, b)` where it meets `(c, d)`.
* `unitVec`: unit complex vector in the direction of `v`.
* `prevSegs`, `prevPts`: earlier segments and endpoints in the sequential near-point ordering.
* `GenericPathSetup`: packaged generic near-points `m`, global jog radius `r > 0`, sorted
  crossing lists `sortedSegs`, and pairwise ball-isolation guarantees.

## Main results

* `segPt_eq_lineInter`, `param_eq_crossParam`, `dot2_unitVec`: algebraic intersection and
  normalization lemmas.
* `exists_generic_path_setup`: constructs a `GenericPathSetup` for any non-degenerate base
  segment family `S₀` with pairwise non-parallel open crossings and any finite list of endpoint
  pairs in `V₀`.
-/

public section

namespace Papers.arxiv_2308_10600

open scoped BigOperators

/-! ### 1. Affine Line Intersections and Segment Distance Helpers -/

/-- Intersection point of the affine lines through `(a, b)` and `(c, d)` (meaningful when
`cross2 (b - a) (d - c) ≠ 0`). -/
noncomputable def lineInter (a b c d : ℂ) : ℂ :=
  segPt a b (cross2 (c - a) (d - c) / cross2 (b - a) (d - c))

/-- The unique parameter `τ` on `(a, b)` where it crosses `(c, d)` when non-parallel. -/
noncomputable def crossParam (a b c d : ℂ) : ℝ :=
  cross2 (c - a) (d - c) / cross2 (b - a) (d - c)

/-- Unit vector in the direction of `v`. -/
noncomputable def unitVec (v : ℂ) : ℂ :=
  (‖v‖⁻¹ : ℝ) • v

/-- `lineInter` equals `segPt` at `crossParam`. -/
theorem lineInter_eq_segPt_crossParam (a b c d : ℂ) :
    lineInter a b c d = segPt a b (crossParam a b c d) := by rfl

private theorem cross2_sub_left (a b c : ℂ) : cross2 (a - b) c = cross2 a c - cross2 b c := by
  rw [sub_eq_add_neg, cross2_add_left, cross2_neg_left, sub_eq_add_neg]

private theorem cross2_sub_right (a b c : ℂ) : cross2 a (b - c) = cross2 a b - cross2 a c := by
  rw [sub_eq_add_neg, cross2_add_right, cross2_neg_right, sub_eq_add_neg]

/-- If `segPt a b s = segPt c d t` and `cross2 (b - a) (d - c) ≠ 0`, then
`s = crossParam a b c d`. -/
theorem param_eq_crossParam {a b c d : ℂ} {s t : ℝ}
    (hcross : cross2 (b - a) (d - c) ≠ 0) (heq : segPt a b s = segPt c d t) :
    s = crossParam a b c d := by
  have hsub : s • (b - a) - t • (d - c) = c - a := by
    rw [segPt_eq, segPt_eq] at heq; linear_combination heq
  have hmul : s * cross2 (b - a) (d - c) = cross2 (c - a) (d - c) := by
    have h1 := congrArg (fun z => cross2 z (d - c)) hsub
    rw [cross2_sub_left, cross2_smul_left, cross2_smul_left, cross2_self, mul_zero, sub_zero] at h1
    exact h1
  exact eq_div_of_mul_eq hcross hmul

/-- If `segPt a b s = segPt c d t` and `cross2 (b - a) (d - c) ≠ 0`, then the intersection point
equals `lineInter a b c d`. -/
theorem segPt_eq_lineInter {a b c d : ℂ} {s t : ℝ}
    (hcross : cross2 (b - a) (d - c) ≠ 0) (heq : segPt a b s = segPt c d t) :
    segPt a b s = lineInter a b c d := by
  rw [lineInter_eq_segPt_crossParam, param_eq_crossParam hcross heq]

/-- `unitVec v` has unit dot-product norm for `v ≠ 0`. -/
theorem dot2_unitVec {v : ℂ} (hv : v ≠ 0) : dot2 (unitVec v) (unitVec v) = 1 := by
  rw [unitVec, dot2_smul_left, dot2_smul_right, dot2_self_eq_normSq, Complex.normSq_eq_norm_sq]
  have hpos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  field_simp

/-- Unfolding helper for `unitVec`. -/
theorem unitVec_eq (v : ℂ) : unitVec v = (‖v‖⁻¹ : ℝ) • v := by rfl

/-- `cross2 (Complex.I * d) v = -dot2 d v`, allowing orthogonality avoidance to be expressed
as line avoidance. -/
private theorem cross2_I_mul_left (d v : ℂ) : cross2 (Complex.I * d) v = -dot2 d v := by
  rw [cross2_eq, dot2_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add]
  ring

/-- Distance between two points on the same segment `(a, b)`. -/
theorem norm_segPt_sub_segPt (a b : ℂ) (s t : ℝ) :
    ‖segPt a b s - segPt a b t‖ = |s - t| * ‖b - a‖ := by
  have h : segPt a b s - segPt a b t = (s - t) • (b - a) := by
    rw [segPt_eq, segPt_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Convexity of the closed Euclidean ball for `segPt`. -/
theorem norm_segPt_sub_le {a b x : ℂ} {r t : ℝ}
    (ha : ‖a - x‖ ≤ r) (hb : ‖b - x‖ ≤ r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖segPt a b t - x‖ ≤ r := by
  have h : segPt a b t - x = (1 - t) • (a - x) + t • (b - x) := by
    rw [segPt_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  rw [h]
  calc ‖(1 - t) • (a - x) + t • (b - x)‖
      ≤ ‖(1 - t) • (a - x)‖ + ‖t • (b - x)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - x‖ + t * ‖b - x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
          Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * r + t * r := by
        have h1 : 0 ≤ 1 - t := by linarith [ht.2]
        nlinarith [ht.1, ha, hb]
    _ = r := by ring

/-- Shifting along `segPt m t τ` by `ρ • unitVec (t - m)` shifts the parameter by
`ρ / ‖t - m‖`. -/
theorem segPt_add_smul_unitVec {m t : ℂ} (_hmt : m ≠ t) (τ ρ : ℝ) :
    segPt m t τ + ρ • unitVec (t - m) = segPt m t (τ + ρ / ‖t - m‖) := by
  rw [unitVec, segPt_eq, segPt_eq, smul_smul, add_smul, add_assoc, div_eq_mul_inv]

/-- Subtracting `ρ • unitVec (t - m)` from `segPt m t τ` shifts the parameter by
`- ρ / ‖t - m‖`. -/
theorem segPt_sub_smul_unitVec {m t : ℂ} (hmt : m ≠ t) (τ ρ : ℝ) :
    segPt m t τ - ρ • unitVec (t - m) = segPt m t (τ - ρ / ‖t - m‖) := by
  have h := segPt_add_smul_unitVec hmt τ (-ρ)
  rw [neg_smul, ← sub_eq_add_neg, neg_div, ← sub_eq_add_neg] at h
  exact h

/-- Point-to-segment separation for a finite family of points and closed segments. -/
private theorem exists_pos_sep_pts_segs (P : Finset ℂ) (E : Finset (ℂ × ℂ)) :
    ∃ δ > 0, ∀ p ∈ P, ∀ e ∈ E, ¬ OnClosedSeg e.1 e.2 p →
      ∀ z : ℂ, ‖z - p‖ < δ → ¬ OnClosedSeg e.1 e.2 z := by
  classical
  have hsingle : ∀ (p : ℂ) (F : Finset (ℂ × ℂ)), ∃ δ₂ > 0,
      ∀ e ∈ F, ¬ OnClosedSeg e.1 e.2 p → ∀ z : ℂ, ‖z - p‖ < δ₂ → ¬ OnClosedSeg e.1 e.2 z := by
    intro p F
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert e E' _ ihe =>
      obtain ⟨δa, hδa, ha⟩ := ihe
      by_cases hmem : OnClosedSeg e.1 e.2 p
      · refine ⟨δa, hδa, fun e' he' hnot z hz => ?_⟩
        rcases Finset.mem_insert.mp he' with rfl | he''
        · exact absurd hmem hnot
        · exact ha e' he'' hnot z hz
      · obtain ⟨δb, hδb, hb⟩ := exists_pos_dist_closedSeg hmem
        refine ⟨min δa δb, lt_min hδa hδb, fun e' he' hnot z hz => ?_⟩
        rcases Finset.mem_insert.mp he' with rfl | he''
        · exact hb z (hz.trans_le (min_le_right _ _))
        · exact ha e' he'' hnot z (hz.trans_le (min_le_left _ _))
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert p P' _ ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := ih
    obtain ⟨δ₂, hδ₂, h2⟩ := hsingle p E
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq e he hnot z hz => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact h2 e he hnot z (hz.trans_le (min_le_right _ _))
    · exact h1 q hq' e he hnot z (hz.trans_le (min_le_left _ _))

/-- Pairwise Euclidean separation of a finite set of points. -/
private theorem exists_pos_sep_pts (P : Finset ℂ) :
    ∃ δ > 0, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ ‖x - y‖ := by
  classical
  have hsingle : ∀ (x : ℂ) (Q : Finset ℂ), ∃ δ₂ > 0, ∀ y ∈ Q, x ≠ y → δ₂ ≤ ‖x - y‖ := by
    intro x Q
    induction Q using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert y Q' _ ihy =>
      obtain ⟨δa, hδa, ha⟩ := ihy
      by_cases hxy : x = y
      · refine ⟨δa, hδa, fun z hz hne => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact absurd hxy hne
        · exact ha z hz' hne
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        refine ⟨min δa ‖x - y‖, lt_min hδa hpos, fun z hz hne => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (ha z hz' hne)
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x P' _ ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := ih
    obtain ⟨δ₂, hδ₂, hx⟩ := hsingle x P'
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha b hb hne => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact (min_le_right _ _).trans (hx b hb' hne)
    · rw [norm_sub_rev]
      exact (min_le_right _ _).trans (hx a ha' hne.symm)
    · exact (min_le_left _ _).trans (h1 a ha' b hb' hne)

/-- Sort a finite set `S` into a duplicate-free list strictly increasing along an injective
function `f : α → ℝ`. -/
private theorem exists_sorted_list_of_inj {α : Type*} (S : Finset α) (f : α → ℝ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∃ L : List α, (∀ x, x ∈ L ↔ x ∈ S) ∧ L.length = S.card ∧ L.Nodup ∧
      L.Pairwise (fun x y => f x < f y) := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    exact ⟨[], by simp, by simp, List.nodup_nil, List.Pairwise.nil⟩
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, hmin⟩ := S.exists_min_image f hne
    have hcard : (S.erase a).card = k := by
      rw [Finset.card_erase_of_mem haS, hn]; omega
    obtain ⟨L', hmem', hlen', hnd', hpw'⟩ :=
      ih (S.erase a) (fun x hx y hy => hinj x (Finset.mem_of_mem_erase hx) y
        (Finset.mem_of_mem_erase hy)) hcard
    refine ⟨a :: L', fun x => ?_, by simp [hlen'], ?_, ?_⟩
    · simp only [List.mem_cons, hmem', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact haS
        · exact hx
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hxa, hx⟩
    · exact List.nodup_cons.mpr ⟨fun haL => (Finset.mem_erase.mp ((hmem' a).mp haL)).1 rfl, hnd'⟩
    · refine List.Pairwise.cons (fun b hb => ?_) hpw'
      have hb_er := (hmem' b).mp hb
      rcases eq_or_lt_of_le (hmin b (Finset.mem_of_mem_erase hb_er)) with heq | hlt
      · exact absurd (hinj b (Finset.mem_of_mem_erase hb_er) a haS heq.symm)
          (Finset.mem_erase.mp hb_er).1
      · exact hlt

/-! ### 2. Generic Near-Points for `t` Simultaneous Paths -/

/-- The segment collection `E_prev` for index `k`: base segments `S₀` plus earlier stubs and
earlier chords. -/
noncomputable def prevSegs {t : ℕ} (S₀ : Finset (ℂ × ℂ)) (ends : Fin t → ℂ × ℂ)
    (m : Fin t → ℂ) (k : ℕ) : Finset (ℂ × ℂ) :=
  let _ := Classical.decEq ℂ
  S₀ ∪ ((Finset.univ : Finset (Fin t)).filter (fun r => r.val < k)).image
      (fun r => ((ends r).1, m r)) ∪
    ((Finset.univ : Finset (Fin t)).filter (fun r => r.val < k)).image
      (fun r => (m r, (ends r).2))

/-- Membership characterization for `prevSegs`. -/
theorem mem_prevSegs_iff {t : ℕ} (S₀ : Finset (ℂ × ℂ)) (ends : Fin t → ℂ × ℂ)
    (m : Fin t → ℂ) (k : ℕ) (e : ℂ × ℂ) :
    e ∈ prevSegs S₀ ends m k ↔
      e ∈ S₀ ∨ (∃ r : Fin t, r.val < k ∧ e = ((ends r).1, m r)) ∨
        (∃ r : Fin t, r.val < k ∧ e = (m r, (ends r).2)) := by
  classical
  simp only [prevSegs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, eq_comm, or_assoc]

/-- Cardinality bound `|(prevSegs S₀ ends m k)| ≤ S₀.card + 2 * k`. -/
theorem card_prevSegs_le {t : ℕ} (S₀ : Finset (ℂ × ℂ)) (ends : Fin t → ℂ × ℂ)
    (m : Fin t → ℂ) (k : ℕ) : (prevSegs S₀ ends m k).card ≤ S₀.card + 2 * k := by
  classical
  have hfilt : ((Finset.univ : Finset (Fin t)).filter (fun r => r.val < k)).card ≤ k := by
    have hinj : Function.Injective (fun r : Fin t => r.val) := Fin.val_injective
    calc ((Finset.univ : Finset (Fin t)).filter (fun r => r.val < k)).card
        = (((Finset.univ : Finset (Fin t)).filter (fun r => r.val < k)).image Fin.val).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.range k).card := by
          refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      _ = k := Finset.card_range k
  dsimp only [prevSegs]
  calc (S₀ ∪ _ ∪ _).card
      ≤ (S₀ ∪ _).card + ((Finset.univ.filter (fun r : Fin t => r.val < k)).image
          (fun r => (m r, (ends r).2))).card := Finset.card_union_le _ _
    _ ≤ S₀.card + ((Finset.univ.filter (fun r : Fin t => r.val < k)).image
          (fun r => ((ends r).1, m r))).card +
        ((Finset.univ.filter (fun r : Fin t => r.val < k)).image
          (fun r => (m r, (ends r).2))).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ S₀.card + k + k :=
        Nat.add_le_add (Nat.add_le_add_left (Finset.card_image_le.trans hfilt) _)
          (Finset.card_image_le.trans hfilt)
    _ = S₀.card + 2 * k := by omega

/-- All endpoints occurring in `V₀`, `S₀`, and earlier near-points `m r` (`r < k`). -/
noncomputable def prevPts {t : ℕ} (V₀ : Finset ℂ) (S₀ : Finset (ℂ × ℂ))
    (m : Fin t → ℂ) (k : ℕ) : Finset ℂ :=
  let _ := Classical.decEq ℂ
  V₀ ∪ S₀.image Prod.fst ∪ S₀.image Prod.snd ∪
    ((Finset.univ : Finset (Fin t)).filter (fun r => r.val < k)).image m

/-- Membership characterization for `prevPts`. -/
theorem mem_prevPts_iff {t : ℕ} (V₀ : Finset ℂ) (S₀ : Finset (ℂ × ℂ))
    (m : Fin t → ℂ) (k : ℕ) (p : ℂ) :
    p ∈ prevPts V₀ S₀ m k ↔
      p ∈ V₀ ∨ (∃ e ∈ S₀, e.1 = p) ∨ (∃ e ∈ S₀, e.2 = p) ∨
        (∃ r : Fin t, r.val < k ∧ m r = p) := by
  classical
  simp only [prevPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, or_assoc]

/-- Existence of generic near-points `m : Fin t → ℂ` for `t` simultaneous long paths. -/
private theorem exists_generic_near_points (V₀ : Finset ℂ) (S₀ : Finset (ℂ × ℂ))
    (hS₀_ne : ∀ e ∈ S₀, e.1 ≠ e.2)
    {t : ℕ} (ends : Fin t → ℂ × ℂ)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    (hends_ne : ∀ j, (ends j).1 ≠ (ends j).2) :
    ∃ m : Fin t → ℂ,
      (∀ j : Fin t, m j ∉ V₀) ∧
      (∀ j : Fin t, m j ≠ (ends j).1 ∧ m j ≠ (ends j).2) ∧
      (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → m j₁ ≠ m j₂) ∧
      (∀ j : Fin t, cross2 ((ends j).2 - (ends j).1) (m j - (ends j).1) ≠ 0) ∧
      (∀ j : Fin t, ∀ p ∈ prevPts V₀ S₀ m j.val,
        p ≠ (ends j).1 → cross2 (p - (ends j).1) (m j - (ends j).1) ≠ 0) ∧
      (∀ j : Fin t, ∀ p ∈ prevPts V₀ S₀ m j.val,
        p ≠ (ends j).2 → cross2 (p - (ends j).2) (m j - (ends j).2) ≠ 0) ∧
      (∀ j : Fin t, ∀ e ∈ prevSegs S₀ ends m j.val,
        ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ¬ OnClosedSeg e.1 e.2 (segPt (ends j).1 (m j) τ)) ∧
      (∀ j : Fin t, ∀ e ∈ prevSegs S₀ ends m j.val,
        cross2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0 ∧
        dot2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0) ∧
      (∀ j : Fin t, ∀ e₁ ∈ prevSegs S₀ ends m j.val, ∀ e₂ ∈ prevSegs S₀ ends m j.val,
        cross2 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
        lineInter e₁.1 e₁.2 e₂.1 e₂.2 ≠ (ends j).2 →
        cross2 (lineInter e₁.1 e₁.2 e₂.1 e₂.2 - (ends j).2) (m j - (ends j).2) ≠ 0) := by
  classical
  suffices hpref : ∀ n ≤ t, ∃ m : Fin t → ℂ,
      (∀ j : Fin t, j.val < n → m j ∉ V₀) ∧
      (∀ j : Fin t, j.val < n → m j ≠ (ends j).1 ∧ m j ≠ (ends j).2) ∧
      (∀ j₁ j₂ : Fin t, j₁.val < n → j₂.val < n → j₁ ≠ j₂ → m j₁ ≠ m j₂) ∧
      (∀ j : Fin t, j.val < n → cross2 ((ends j).2 - (ends j).1) (m j - (ends j).1) ≠ 0) ∧
      (∀ j : Fin t, j.val < n → ∀ p ∈ prevPts V₀ S₀ m j.val,
        p ≠ (ends j).1 → cross2 (p - (ends j).1) (m j - (ends j).1) ≠ 0) ∧
      (∀ j : Fin t, j.val < n → ∀ p ∈ prevPts V₀ S₀ m j.val,
        p ≠ (ends j).2 → cross2 (p - (ends j).2) (m j - (ends j).2) ≠ 0) ∧
      (∀ j : Fin t, j.val < n → ∀ e ∈ prevSegs S₀ ends m j.val,
        ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ¬ OnClosedSeg e.1 e.2 (segPt (ends j).1 (m j) τ)) ∧
      (∀ j : Fin t, j.val < n → ∀ e ∈ prevSegs S₀ ends m j.val,
        cross2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0 ∧
        dot2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0) ∧
      (∀ j : Fin t, j.val < n →
        ∀ e₁ ∈ prevSegs S₀ ends m j.val, ∀ e₂ ∈ prevSegs S₀ ends m j.val,
        cross2 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
        lineInter e₁.1 e₁.2 e₂.1 e₂.2 ≠ (ends j).2 →
        cross2 (lineInter e₁.1 e₁.2 e₂.1 e₂.2 - (ends j).2) (m j - (ends j).2) ≠ 0) by
    obtain ⟨m, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpref t le_rfl
    exact ⟨m, fun j => h1 j j.isLt, fun j => h2 j j.isLt,
      fun j₁ j₂ hne => h3 j₁ j₂ j₁.isLt j₂.isLt hne, fun j => h4 j j.isLt,
      fun j => h5 j j.isLt, fun j => h6 j j.isLt, fun j => h7 j j.isLt,
      fun j => h8 j j.isLt, fun j => h9 j j.isLt⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp⟩
  | succ n ih =>
    intro hnt
    obtain ⟨m, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih (Nat.le_of_succ_le hnt)
    let j₀ : Fin t := ⟨n, hnt⟩
    let s₀ : ℂ := (ends j₀).1
    let t₀ : ℂ := (ends j₀).2
    have hst : s₀ ≠ t₀ := hends_ne j₀
    let P := prevPts V₀ S₀ m n
    let Eall := prevSegs S₀ ends m n
    have hEall_ne : ∀ e ∈ Eall, e.1 ≠ e.2 := by
      intro e he
      rcases (mem_prevSegs_iff _ _ _ _ _).mp he with heS | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact hS₀_ne e heS
      · exact (h2 r hr).1.symm
      · exact (h2 r hr).2
    have hEall_pts : ∀ e ∈ Eall, e.1 ∈ P ∧ e.2 ∈ P := by
      intro e he
      rcases (mem_prevSegs_iff _ _ _ _ _).mp he with heS | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact ⟨(mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨e, heS, rfl⟩)),
          (mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨e, heS, rfl⟩)))⟩
      · exact ⟨(mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem r).1),
          (mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))⟩
      · exact ⟨(mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))),
          (mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem r).2)⟩
    let S : Finset ℂ := P.erase s₀
    have hSc : ∀ p ∈ S, p ≠ s₀ := fun p hp => (Finset.mem_erase.mp hp).1
    let E : Finset (ℂ × ℂ) := Eall.filter fun e => ¬ OnClosedSeg e.1 e.2 s₀
    have hEc : ∀ e ∈ E, ¬ OnClosedSeg e.1 e.2 s₀ := fun e he => (Finset.mem_filter.mp he).2
    let L₁ : Finset (ℂ × ℂ) := (P.erase s₀).image fun p => (s₀, p - s₀)
    let L₂ : Finset (ℂ × ℂ) := (P.erase t₀).image fun p => (t₀, p - t₀)
    let L₃ : Finset (ℂ × ℂ) := Eall.image fun e => (t₀, e.2 - e.1)
    let L₄ : Finset (ℂ × ℂ) := Eall.image fun e => (t₀, Complex.I * (e.2 - e.1))
    let interPairs := (Eall ×ˢ Eall).filter fun q =>
      cross2 (q.1.2 - q.1.1) (q.2.2 - q.2.1) ≠ 0 ∧ lineInter q.1.1 q.1.2 q.2.1 q.2.2 ≠ t₀
    let L₅ : Finset (ℂ × ℂ) :=
      interPairs.image fun q => (t₀, lineInter q.1.1 q.1.2 q.2.1 q.2.2 - t₀)
    let L : Finset (ℂ × ℂ) := L₁ ∪ L₂ ∪ L₃ ∪ L₄ ∪ L₅
    have hL : ∀ p ∈ L, p.2 ≠ 0 := by
      intro p hp
      simp only [L, L₁, L₂, L₃, L₄, L₅, interPairs, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
      rcases hp with (((⟨q, ⟨hq, _⟩, rfl⟩ | ⟨q, ⟨hq, _⟩, rfl⟩) | ⟨e, he, rfl⟩) |
          ⟨e, he, rfl⟩) | ⟨q, ⟨_, _, hne⟩, rfl⟩
      · exact sub_ne_zero.mpr hq
      · exact sub_ne_zero.mpr hq
      · exact sub_ne_zero.mpr (hEall_ne e he).symm
      · exact mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (hEall_ne e he).symm)
      · exact sub_ne_zero.mpr hne
    obtain ⟨m₀, _, hm₀_ne_s, hm₀_S, hm₀_E, hm₀_L⟩ :=
      exists_pt_in_ball_avoiding s₀ one_pos S hSc E hEc L hL
    let m' : Fin t → ℂ := Function.update m j₀ m₀
    have hm'_lt : ∀ r : Fin t, r.val < n → m' r = m r := fun r hr =>
      Function.update_of_ne (fun h => by rw [h] at hr; exact Nat.lt_irrefl n hr) _ _
    have hm'_eq : m' j₀ = m₀ := Function.update_self j₀ m₀ m
    have hprevSegs_eq : ∀ k ≤ n, prevSegs S₀ ends m' k = prevSegs S₀ ends m k := by
      intro k hk; ext e
      simp only [mem_prevSegs_iff]
      constructor
      · rintro (he | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact Or.inl he
        · exact Or.inr (Or.inl ⟨r, hr, by rw [hm'_lt r (lt_of_lt_of_le hr hk)]⟩)
        · exact Or.inr (Or.inr ⟨r, hr, by rw [hm'_lt r (lt_of_lt_of_le hr hk)]⟩)
      · rintro (he | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact Or.inl he
        · exact Or.inr (Or.inl ⟨r, hr, by rw [hm'_lt r (lt_of_lt_of_le hr hk)]⟩)
        · exact Or.inr (Or.inr ⟨r, hr, by rw [hm'_lt r (lt_of_lt_of_le hr hk)]⟩)
    have hprevPts_eq : ∀ k ≤ n, prevPts V₀ S₀ m' k = prevPts V₀ S₀ m k := by
      intro k hk; ext p
      simp only [mem_prevPts_iff]
      constructor
      · rintro (h | h | h | ⟨r, hr, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨r, hr, (hm'_lt r (lt_of_lt_of_le hr hk)).symm⟩))
      · rintro (h | h | h | ⟨r, hr, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨r, hr, hm'_lt r (lt_of_lt_of_le hr hk)⟩))
    have hm₀_not_P : m₀ ∉ P := by
      intro hmem
      by_cases hs : m₀ = s₀
      · exact hm₀_ne_s hs
      · exact hm₀_S m₀ (Finset.mem_erase.mpr ⟨hs, hmem⟩) rfl
    have hm₀_not_V₀ : m₀ ∉ V₀ := fun hv => hm₀_not_P ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl hv))
    have hm₀_ne_t : m₀ ≠ t₀ := fun h => hm₀_not_V₀ (h ▸ (hends_mem j₀).2)
    have hm₀_L1 : ∀ p ∈ P, p ≠ s₀ → cross2 (p - s₀) (m₀ - s₀) ≠ 0 := by
      intro p hp hne
      exact hm₀_L (s₀, p - s₀) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp⟩, rfl⟩)))))
    have hm₀_L2 : ∀ p ∈ P, p ≠ t₀ → cross2 (p - t₀) (m₀ - t₀) ≠ 0 := by
      intro p hp hne
      exact hm₀_L (t₀, p - t₀) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp⟩, rfl⟩)))))
    have hm₀_stub : ∀ e ∈ Eall, ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
        ¬ OnClosedSeg e.1 e.2 (segPt s₀ m₀ τ) := by
      intro e he τ hτ hon
      by_cases hs_on : OnClosedSeg e.1 e.2 s₀
      · obtain ⟨u, _, hu⟩ := (onClosedSeg_iff _ _ _).mp hs_on
        obtain ⟨v, _, hv⟩ := (onClosedSeg_iff _ _ _).mp hon
        have hene : e.1 ≠ e.2 := hEall_ne e he
        obtain ⟨q, hq_end, hq_ne, hcol⟩ : ∃ q, (q = e.1 ∨ q = e.2) ∧ q ≠ s₀ ∧
            cross2 (q - s₀) (segPt s₀ m₀ τ - s₀) = 0 := by
          by_cases h1 : e.1 ≠ s₀
          · refine ⟨e.1, Or.inl rfl, h1, ?_⟩
            have hd1 : e.1 - s₀ = (-u) • (e.2 - e.1) := by
              rw [← hu, segPt_eq, neg_smul]; ring
            have hd2 : segPt s₀ m₀ τ - s₀ = (v - u) • (e.2 - e.1) := by
              rw [← hv, ← hu, segPt_eq, segPt_eq, sub_smul]; ring
            rw [hd1, hd2, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
          · push Not at h1
            have h2 : e.2 ≠ s₀ := by rw [← h1]; exact hene.symm
            refine ⟨e.2, Or.inr rfl, h2, ?_⟩
            have hd2 : segPt s₀ m₀ τ - s₀ = v • (e.2 - s₀) := by
              rw [← hv, segPt_eq, h1]; ring
            rw [hd2, cross2_smul_right, cross2_self, mul_zero]
        have hqP : q ∈ P := hq_end.elim (fun h => h ▸ (hEall_pts e he).1)
          (fun h => h ▸ (hEall_pts e he).2)
        have hsub : segPt s₀ m₀ τ - s₀ = τ • (m₀ - s₀) := by rw [segPt_eq]; ring
        rw [hsub, cross2_smul_right] at hcol
        exact hm₀_L1 q hqP hq_ne ((mul_eq_zero.mp hcol).resolve_left hτ.1.ne')
      · exact hm₀_E e (Finset.mem_filter.mpr ⟨he, hs_on⟩) τ ⟨hτ.1.le, hτ.2⟩ hon
    refine ⟨m', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hm'_lt j hlt]; exact h1 j hlt
      · have : j = j₀ := Fin.ext heq; rw [this, hm'_eq]; exact hm₀_not_V₀
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hm'_lt j hlt]; exact h2 j hlt
      · have : j = j₀ := Fin.ext heq; rw [this, hm'_eq]; exact ⟨hm₀_ne_s, hm₀_ne_t⟩
    · intro j₁ j₂ hj₁ hj₂ hne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hlt₁ | heq₁ <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hlt₂ | heq₂
      · rw [hm'_lt j₁ hlt₁, hm'_lt j₂ hlt₂]; exact h3 j₁ j₂ hlt₁ hlt₂ hne
      · have h2eq : j₂ = j₀ := Fin.ext heq₂
        rw [hm'_lt j₁ hlt₁, h2eq, hm'_eq]
        intro heq
        exact hm₀_not_P ((mem_prevPts_iff _ _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inr ⟨j₁, hlt₁, heq⟩))))
      · have h1eq : j₁ = j₀ := Fin.ext heq₁
        rw [h1eq, hm'_eq, hm'_lt j₂ hlt₂]
        intro heq
        exact hm₀_not_P ((mem_prevPts_iff _ _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inr ⟨j₂, hlt₂, heq.symm⟩))))
      · exact absurd (Fin.ext (heq₁.trans heq₂.symm)) hne
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hm'_lt j hlt]; exact h4 j hlt
      · have : j = j₀ := Fin.ext heq
        rw [this, hm'_eq]
        exact hm₀_L1 t₀ ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j₀).2)) hst.symm
    · intro j hj p hp hne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hprevPts_eq j.val hlt.le] at hp; rw [hm'_lt j hlt]; exact h5 j hlt p hp hne
      · have hjeq : j = j₀ := Fin.ext heq
        subst hjeq
        rw [hm'_eq]; rw [hprevPts_eq n le_rfl] at hp
        exact hm₀_L1 p hp hne
    · intro j hj p hp hne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hprevPts_eq j.val hlt.le] at hp; rw [hm'_lt j hlt]; exact h6 j hlt p hp hne
      · have hjeq : j = j₀ := Fin.ext heq
        subst hjeq
        rw [hm'_eq]; rw [hprevPts_eq n le_rfl] at hp
        exact hm₀_L2 p hp hne
    · intro j hj e he τ hτ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hprevSegs_eq j.val hlt.le] at he; rw [hm'_lt j hlt]; exact h7 j hlt e he τ hτ
      · have hjeq : j = j₀ := Fin.ext heq
        subst hjeq
        rw [hm'_eq]; rw [hprevSegs_eq n le_rfl] at he
        exact hm₀_stub e he τ hτ
    · intro j hj e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hprevSegs_eq j.val hlt.le] at he; rw [hm'_lt j hlt]; exact h8 j hlt e he
      · have hjeq : j = j₀ := Fin.ext heq
        subst hjeq
        rw [hm'_eq]; rw [hprevSegs_eq n le_rfl] at he
        have hc := hm₀_L (t₀, e.2 - e.1) (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))))
        have hd := hm₀_L (t₀, Complex.I * (e.2 - e.1)) (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)))
        have hsub : t₀ - m₀ = -(m₀ - t₀) := by ring
        rw [hsub]
        constructor
        · rw [cross2_neg_right, neg_ne_zero]; exact hc
        · rw [dot2_neg_right, neg_ne_zero]
          rw [cross2_I_mul_left, neg_ne_zero] at hd
          exact hd
    · intro j hj e₁ he₁ e₂ he₂ hc hne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [hprevSegs_eq j.val hlt.le] at he₁ he₂; rw [hm'_lt j hlt]
        exact h9 j hlt e₁ he₁ e₂ he₂ hc hne
      · have hjeq : j = j₀ := Fin.ext heq
        subst hjeq
        rw [hm'_eq]; rw [hprevSegs_eq n le_rfl] at he₁ he₂
        exact hm₀_L (t₀, lineInter e₁.1 e₁.2 e₂.1 e₂.2 - t₀)
          (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(e₁, e₂), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨he₁, he₂⟩, hc, hne⟩, rfl⟩))

/-! ### 3. Packaged Generic Path Setup with Global Crossing-Ball Isolation -/

/-- Packaged generic near-point perturbation, sorted crossing lists, and global ball-isolation
radius `r > 0` for `t` simultaneous long-path chords over `(V₀, S₀)`. -/
structure GenericPathSetup (V₀ : Finset ℂ) (S₀ : Finset (ℂ × ℂ)) {t : ℕ}
    (ends : Fin t → ℂ × ℂ) where
  /-- Generic near-point `m j` close to `(ends j).1`. -/
  m : Fin t → ℂ
  /-- Global jog radius `r > 0`. -/
  r : ℝ
  /-- Minimum pairwise point separation `δ_pt > 4 * r`. -/
  δ_pt : ℝ
  /-- Sorted list of segments in `prevSegs S₀ ends m j.val` properly crossed by chord `j`. -/
  sortedSegs : Fin t → List (ℂ × ℂ)
  /-- `r > 0`. -/
  r_pos : 0 < r
  /-- `4 * r < δ_pt`. -/
  four_r_lt_pt : 4 * r < δ_pt
  /-- Every stub and chord has length `> 4 * r`. -/
  four_r_lt_len : ∀ j, 4 * r < ‖(ends j).2 - m j‖ ∧ 4 * r < ‖m j - (ends j).1‖
  /-- Near-points avoid `V₀`. -/
  m_notV : ∀ j, m j ∉ V₀
  /-- Near-points differ from both endpoints. -/
  m_ne_ends : ∀ j, m j ≠ (ends j).1 ∧ m j ≠ (ends j).2
  /-- Near-points are pairwise distinct. -/
  m_inj : ∀ j₁ j₂, j₁ ≠ j₂ → m j₁ ≠ m j₂
  /-- Stub and chord are non-collinear. -/
  noncol : ∀ j, cross2 ((ends j).2 - (ends j).1) (m j - (ends j).1) ≠ 0
  /-- Line avoidance at `(ends j).1`. -/
  L1 : ∀ j, ∀ p ∈ prevPts V₀ S₀ m j.val,
    p ≠ (ends j).1 → cross2 (p - (ends j).1) (m j - (ends j).1) ≠ 0
  /-- Line avoidance at `(ends j).2`. -/
  L2 : ∀ j, ∀ p ∈ prevPts V₀ S₀ m j.val,
    p ≠ (ends j).2 → cross2 (p - (ends j).2) (m j - (ends j).2) ≠ 0
  /-- Every stub avoids all earlier segments away from `(ends j).1`. -/
  stub_avoid : ∀ j, ∀ e ∈ prevSegs S₀ ends m j.val,
    ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ¬ OnClosedSeg e.1 e.2 (segPt (ends j).1 (m j) τ)
  /-- Every chord is non-parallel and non-orthogonal to every earlier segment. -/
  nonpar : ∀ j, ∀ e ∈ prevSegs S₀ ends m j.val,
    cross2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0 ∧ dot2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0
  /-- Membership characterization for `sortedSegs j`. -/
  mem_sortedSegs : ∀ j e, e ∈ sortedSegs j ↔
    e ∈ prevSegs S₀ ends m j.val ∧ SegProperCrosses (m j) (ends j).2 e.1 e.2
  /-- Length bound `(sortedSegs j).length ≤ S₀.card + 2 * t`. -/
  len_sortedSegs_le : ∀ j, (sortedSegs j).length ≤ S₀.card + 2 * t
  /-- `sortedSegs j` has no duplicates. -/
  nodup_sortedSegs : ∀ j, (sortedSegs j).Nodup
  /-- Every segment in `allSegs = prevSegs S₀ ends m t` is non-degenerate. -/
  allSegs_ne : ∀ e ∈ prevSegs S₀ ends m t, e.1 ≠ e.2
  /-- Every crossing point lies in the open interior of both chord `j` and `e`. -/
  cross_spec : ∀ j e, e ∈ sortedSegs j →
    crossParam (m j) (ends j).2 e.1 e.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
    OnOpenSeg e.1 e.2 (segPt (m j) (ends j).2 (crossParam (m j) (ends j).2 e.1 e.2))
  /-- All crossing points are pairwise distinct across `(j, e)`. -/
  cross_inj : ∀ j₁ j₂ e₁ e₂, e₁ ∈ sortedSegs j₁ → e₂ ∈ sortedSegs j₂ →
    segPt (m j₁) (ends j₁).2 (crossParam (m j₁) (ends j₁).2 e₁.1 e₁.2) =
      segPt (m j₂) (ends j₂).2 (crossParam (m j₂) (ends j₂).2 e₂.1 e₂.2) →
    j₁ = j₂ ∧ e₁ = e₂
  /-- Distance from every crossing point to every point in `prevPts V₀ S₀ m t` is `≥ δ_pt`. -/
  cross_dist_pt : ∀ j e, e ∈ sortedSegs j → ∀ p ∈ prevPts V₀ S₀ m t,
    δ_pt ≤ ‖segPt (m j) (ends j).2 (crossParam (m j) (ends j).2 e.1 e.2) - p‖
  /-- Every ball of radius `2 * r` around a crossing avoids all other segments in `allSegs`. -/
  ball_avoid_seg : ∀ j e, e ∈ sortedSegs j → ∀ e' ∈ prevSegs S₀ ends m t,
    e' ≠ (m j, (ends j).2) → e' ≠ e →
    ∀ z : ℂ, ‖z - segPt (m j) (ends j).2 (crossParam (m j) (ends j).2 e.1 e.2)‖ ≤ 2 * r →
      ¬ OnClosedSeg e'.1 e'.2 z
  /-- Distinct crossing balls of radius `r` are pairwise disjoint. -/
  ball_disj : ∀ j₁ j₂ e₁ e₂, e₁ ∈ sortedSegs j₁ → e₂ ∈ sortedSegs j₂ →
    (j₁ ≠ j₂ ∨ e₁ ≠ e₂) →
    ∀ z : ℂ,
      ‖z - segPt (m j₁) (ends j₁).2 (crossParam (m j₁) (ends j₁).2 e₁.1 e₁.2)‖ ≤ r →
      ‖z - segPt (m j₂) (ends j₂).2 (crossParam (m j₂) (ends j₂).2 e₂.1 e₂.2)‖ ≤ r →
      False
  /-- Strict parameter spacing `3 * r / ‖t - m‖` from endpoints and between crossings. -/
  param_gap : ∀ j,
    let δ := r / ‖(ends j).2 - m j‖
    (∀ q : Fin (sortedSegs j).length,
      let τ := crossParam (m j) (ends j).2 ((sortedSegs j)[q]).1 ((sortedSegs j)[q]).2
      3 * δ < τ ∧ τ + 3 * δ < 1) ∧
    (∀ q₁ q₂ : Fin (sortedSegs j).length, q₁.val < q₂.val →
      crossParam (m j) (ends j).2 ((sortedSegs j)[q₁]).1 ((sortedSegs j)[q₁]).2 + 3 * δ <
      crossParam (m j) (ends j).2 ((sortedSegs j)[q₂]).1 ((sortedSegs j)[q₂]).2)

/-- Existence of a `GenericPathSetup` for any non-degenerate base segment family `S₀` with
pairwise non-parallel open intersections and any `t` endpoint pairs in `V₀`. -/
theorem exists_generic_path_setup
    (V₀ : Finset ℂ) (S₀ : Finset (ℂ × ℂ))
    (hS₀_ne : ∀ e ∈ S₀, e.1 ≠ e.2)
    (hS₀_nonpar : ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, e₁ ≠ e₂ →
      ∀ z : ℂ, OnOpenSeg e₁.1 e₁.2 z → OnOpenSeg e₂.1 e₂.2 z →
        cross2 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0)
    {t : ℕ} (ends : Fin t → ℂ × ℂ)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    (hends_ne : ∀ j, (ends j).1 ≠ (ends j).2) :
    Nonempty (GenericPathSetup V₀ S₀ ends) := by
  classical
  obtain ⟨m, hm_notV, hm_ne_ends, hm_inj, hm_noncol, hm_L1, hm_L2, hm_stub, hm_nonpar,
      hm_notriple⟩ :=
    exists_generic_near_points V₀ S₀ hS₀_ne ends hends_mem hends_ne
  let allSegs := prevSegs S₀ ends m t
  let allPts := prevPts V₀ S₀ m t
  have hallSegs_ne : ∀ e ∈ allSegs, e.1 ≠ e.2 := by
    intro e he
    rcases (mem_prevSegs_iff _ _ _ _ _).mp he with heS | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · exact hS₀_ne e heS
    · exact (hm_ne_ends r).1.symm
    · exact (hm_ne_ends r).2
  have hprev_sub_all : ∀ j : Fin t, prevSegs S₀ ends m j.val ⊆ allSegs := by
    intro j e he
    rcases (mem_prevSegs_iff _ _ _ _ _).mp he with h | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h)
    · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨r, hr.trans j.isLt, rfl⟩))
    · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨r, hr.trans j.isLt, rfl⟩))
  have hchord_mem_all : ∀ j : Fin t, (m j, (ends j).2) ∈ allSegs := fun j =>
    (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j, j.isLt, rfl⟩))
  have hallPts_mem : ∀ j : Fin t, (ends j).1 ∈ allPts ∧ (ends j).2 ∈ allPts ∧ m j ∈ allPts := by
    intro j
    exact ⟨(mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j).1),
      (mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j).2),
      (mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨j, j.isLt, rfl⟩)))⟩
  let crossSegs (j : Fin t) : Finset (ℂ × ℂ) :=
    (prevSegs S₀ ends m j.val).filter fun e => SegProperCrosses (m j) (ends j).2 e.1 e.2
  have hcross_card : ∀ j : Fin t, (crossSegs j).card ≤ S₀.card + 2 * t := fun j =>
    (Finset.card_filter_le _ _).trans
      ((card_prevSegs_le S₀ ends m j.val).trans (by have := j.isLt; omega))
  let crossPt (j : Fin t) (e : ℂ × ℂ) : ℂ :=
    segPt (m j) (ends j).2 (crossParam (m j) (ends j).2 e.1 e.2)
  have hcross_param_spec : ∀ j : Fin t, ∀ e ∈ crossSegs j,
      crossParam (m j) (ends j).2 e.1 e.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      OnOpenSeg e.1 e.2 (crossPt j e) ∧
      cross2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0 ∧
      dot2 (e.2 - e.1) ((ends j).2 - m j) ≠ 0 := by
    intro j e he
    obtain ⟨he_prev, hcr⟩ := Finset.mem_filter.mp he
    obtain ⟨hnp, hno⟩ := hm_nonpar j e he_prev
    obtain ⟨s, hs, w, hw, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    have hc_flip : cross2 ((ends j).2 - m j) (e.2 - e.1) ≠ 0 := by
      rw [cross2_antisymm]; exact neg_ne_zero.mpr hnp
    have hs_eq : s = crossParam (m j) (ends j).2 e.1 e.2 := param_eq_crossParam hc_flip heq
    refine ⟨hs_eq ▸ hs, ?_, hnp, hno⟩
    dsimp only [crossPt]; rw [← hs_eq, heq]
    exact (onOpenSeg_iff _ _ _).mpr ⟨w, hw, rfl⟩
  have hall_nonpar_open : ∀ e₁ ∈ allSegs, ∀ e₂ ∈ allSegs, e₁ ≠ e₂ →
      ∀ z : ℂ, OnOpenSeg e₁.1 e₁.2 z → OnOpenSeg e₂.1 e₂.2 z →
        cross2 (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 := by
    intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
    have hstub_disj : ∀ (r : Fin t) (e : ℂ × ℂ), e ∈ prevSegs S₀ ends m r.val →
        ¬ (OnOpenSeg (ends r).1 (m r) z ∧ OnOpenSeg e.1 e.2 z) := by
      intro r e he ⟨h1, h2⟩
      obtain ⟨τ, hτ, rfl⟩ := (onOpenSeg_iff _ _ _).mp h1
      obtain ⟨w, hw, hwz⟩ := (onOpenSeg_iff _ _ _).mp h2
      exact hm_stub r e he τ ⟨hτ.1, hτ.2.le⟩
        ((onClosedSeg_iff _ _ _).mpr ⟨w, ⟨hw.1.le, hw.2.le⟩, hwz⟩)
    have hchord_np : ∀ (r : Fin t) (e : ℂ × ℂ), e ∈ prevSegs S₀ ends m r.val →
        cross2 ((ends r).2 - m r) (e.2 - e.1) ≠ 0 := fun r e he => by
      rw [cross2_antisymm]; exact neg_ne_zero.mpr (hm_nonpar r e he).1
    have hprev_lt : ∀ {q r : Fin t}, q.val < r.val →
        ((ends q).1, m q) ∈ prevSegs S₀ ends m r.val ∧
        (m q, (ends q).2) ∈ prevSegs S₀ ends m r.val := fun hqr =>
      ⟨(mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨_, hqr, rfl⟩)),
        (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨_, hqr, rfl⟩))⟩
    rcases (mem_prevSegs_iff _ _ _ _ _).mp he₁ with h1S | ⟨r₁, _, rfl⟩ | ⟨r₁, _, rfl⟩ <;>
      rcases (mem_prevSegs_iff _ _ _ _ _).mp he₂ with h2S | ⟨r₂, _, rfl⟩ | ⟨r₂, _, rfl⟩
    · exact hS₀_nonpar e₁ h1S e₂ h2S hne z hz₁ hz₂
    · exact (hstub_disj r₂ e₁ ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h1S)) ⟨hz₂, hz₁⟩).elim
    · exact (hm_nonpar r₂ e₁ ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h1S))).1
    · exact (hstub_disj r₁ e₂ ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h2S)) ⟨hz₁, hz₂⟩).elim
    · rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · exact (hstub_disj r₂ _ (hprev_lt hlt).1 ⟨hz₂, hz₁⟩).elim
      · exact absurd (congrArg (fun r => ((ends r).1, m r)) (Fin.ext heq)) hne
      · exact (hstub_disj r₁ _ (hprev_lt hgt).1 ⟨hz₁, hz₂⟩).elim
    · rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · exact (hm_nonpar r₂ _ (hprev_lt hlt).1).1
      · have hr : r₁ = r₂ := Fin.ext heq; subst hr
        have hsub : (ends r₁).2 - m r₁ = ((ends r₁).2 - (ends r₁).1) - (m r₁ - (ends r₁).1) := by
          ring
        rw [hsub, cross2_sub_right, cross2_self, sub_zero, cross2_antisymm, neg_ne_zero]
        exact hm_noncol r₁
      · exact (hstub_disj r₁ _ (hprev_lt hgt).2 ⟨hz₁, hz₂⟩).elim
    · exact hchord_np r₁ e₂ ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h2S))
    · rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · exact (hstub_disj r₂ _ (hprev_lt hlt).2 ⟨hz₂, hz₁⟩).elim
      · have hr : r₁ = r₂ := Fin.ext heq; subst hr
        have hsub : (ends r₁).2 - m r₁ = ((ends r₁).2 - (ends r₁).1) - (m r₁ - (ends r₁).1) := by
          ring
        rw [hsub, cross2_sub_left, cross2_self, sub_zero]
        exact hm_noncol r₁
      · exact hchord_np r₁ _ (hprev_lt hgt).1
    · rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
      · exact (hm_nonpar r₂ _ (hprev_lt hlt).2).1
      · exact absurd (congrArg (fun r => (m r, (ends r).2)) (Fin.ext heq)) hne
      · exact hchord_np r₁ _ (hprev_lt hgt).2
  have hcross_not_allPts : ∀ j : Fin t, ∀ e ∈ crossSegs j, crossPt j e ∉ allPts := by
    intro j e he hp
    obtain ⟨hτ, _, _, _⟩ := hcross_param_spec j e he
    have hne_t : crossPt j e ≠ (ends j).2 := by
      intro h
      have h1 : ‖crossPt j e - segPt (m j) (ends j).2 1‖ = 0 := by
        rw [segPt_one, h, sub_self, norm_zero]
      dsimp only [crossPt] at h1; rw [norm_segPt_sub_segPt] at h1
      have hpos : 0 < ‖(ends j).2 - m j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hm_ne_ends j).2.symm)
      linarith [abs_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpos.ne'), hτ.2]
    have hcol : cross2 (crossPt j e - (ends j).2) (m j - (ends j).2) = 0 := by
      have hsub : crossPt j e - (ends j).2 =
          (1 - crossParam (m j) (ends j).2 e.1 e.2) • (m j - (ends j).2) := by
        dsimp only [crossPt]; rw [segPt_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hsub, cross2_smul_left, cross2_self, mul_zero]
    rcases (mem_prevPts_iff _ _ _ _ _).mp hp with h1 | h2 | h3 | ⟨r, _, hmr⟩
    · exact hm_L2 j _ ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl h1)) hne_t hcol
    · exact hm_L2 j _ ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inl h2))) hne_t hcol
    · exact hm_L2 j _ ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl h3)))) hne_t hcol
    · rcases lt_trichotomy r.val j.val with hlt | heq | hgt
      · exact hm_L2 j _
          ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨r, hlt, hmr⟩)))) hne_t hcol
      · have hrj : r = j := Fin.ext heq; rw [hrj] at hmr
        have h1 : ‖crossPt j e - segPt (m j) (ends j).2 0‖ = 0 := by
          rw [segPt_zero, ← hmr, sub_self, norm_zero]
        dsimp only [crossPt] at h1; rw [norm_segPt_sub_segPt] at h1
        have hpos : 0 < ‖(ends j).2 - m j‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hm_ne_ends j).2.symm)
        linarith [abs_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpos.ne'), hτ.1]
      · exact hm_stub r (m j, (ends j).2)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j, hgt, rfl⟩))) 1 ⟨zero_lt_one, le_rfl⟩
          ((onClosedSeg_iff _ _ _).mpr ⟨crossParam (m j) (ends j).2 e.1 e.2,
            ⟨hτ.1.le, hτ.2.le⟩, by rw [segPt_one]; exact hmr.symm⟩)
  have hcross_not_otherSeg : ∀ j : Fin t, ∀ e ∈ crossSegs j, ∀ e' ∈ allSegs,
      e' ≠ (m j, (ends j).2) → e' ≠ e → ¬ OnClosedSeg e'.1 e'.2 (crossPt j e) := by
    intro j e he e' he' hne_ch hne_e hon'
    obtain ⟨hτ, hopen_e, hnp_e, _⟩ := hcross_param_spec j e he
    have he_prev : e ∈ prevSegs S₀ ends m j.val := (Finset.mem_filter.mp he).1
    have hnotP : crossPt j e ∉ allPts := hcross_not_allPts j e he
    have he'_pts : e'.1 ∈ allPts ∧ e'.2 ∈ allPts := by
      rcases (mem_prevSegs_iff _ _ _ _ _).mp he' with heS | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
      · exact ⟨(mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨e', heS, rfl⟩)),
          (mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨e', heS, rfl⟩)))⟩
      · exact ⟨(hallPts_mem r).1, (hallPts_mem r).2.2⟩
      · exact ⟨(hallPts_mem r).2.2, (hallPts_mem r).2.1⟩
    have hopen_e' : OnOpenSeg e'.1 e'.2 (crossPt j e) := by
      obtain ⟨w, hw, hwz⟩ := (onClosedSeg_iff _ _ _).mp hon'
      refine (onOpenSeg_iff _ _ _).mpr ⟨w, ⟨?_, ?_⟩, hwz⟩
      · rcases eq_or_lt_of_le hw.1 with rfl | hpos
        · rw [segPt_zero] at hwz; exact absurd (hwz ▸ he'_pts.1) hnotP
        · exact hpos
      · rcases eq_or_lt_of_le hw.2 with rfl | hlt
        · rw [segPt_one] at hwz; exact absurd (hwz ▸ he'_pts.2) hnotP
        · exact hlt
    by_cases he'_prev : e' ∈ prevSegs S₀ ends m j.val
    · have hc : cross2 (e.2 - e.1) (e'.2 - e'.1) ≠ 0 :=
        hall_nonpar_open e (hprev_sub_all j he_prev) e' he' hne_e.symm _ hopen_e hopen_e'
      obtain ⟨w₁, _, hw₁⟩ := (onOpenSeg_iff _ _ _).mp hopen_e
      obtain ⟨w₂, _, hw₂⟩ := (onOpenSeg_iff _ _ _).mp hopen_e'
      have hli : crossPt j e = lineInter e.1 e.2 e'.1 e'.2 := by
        rw [← hw₁]; exact segPt_eq_lineInter hc (hw₁.trans hw₂.symm)
      have hne_t : lineInter e.1 e.2 e'.1 e'.2 ≠ (ends j).2 := by
        rw [← hli]; exact fun h => hnotP (h ▸ (hallPts_mem j).2.1)
      have hcol : cross2 (lineInter e.1 e.2 e'.1 e'.2 - (ends j).2) (m j - (ends j).2) = 0 := by
        rw [← hli]
        have hsub : crossPt j e - (ends j).2 =
            (1 - crossParam (m j) (ends j).2 e.1 e.2) • (m j - (ends j).2) := by
          dsimp only [crossPt]; rw [segPt_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
        rw [hsub, cross2_smul_left, cross2_self, mul_zero]
      exact hm_notriple j e he_prev e' he'_prev hc hne_t hcol
    · have hge : ∃ r : Fin t, j.val ≤ r.val ∧
          (e' = ((ends r).1, m r) ∨ e' = (m r, (ends r).2)) := by
        rcases (mem_prevSegs_iff _ _ _ _ _).mp he' with hS | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
        · exact absurd ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl hS)) he'_prev
        · refine ⟨r, ?_, Or.inl rfl⟩
          by_contra hlt; push Not at hlt
          exact he'_prev ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨r, hlt, rfl⟩)))
        · refine ⟨r, ?_, Or.inr rfl⟩
          by_contra hlt; push Not at hlt
          exact he'_prev ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨r, hlt, rfl⟩)))
      obtain ⟨r, hjr, rfl | rfl⟩ := hge
      · have he_prev_r : e ∈ prevSegs S₀ ends m r.val := by
          rcases (mem_prevSegs_iff _ _ _ _ _).mp he_prev with h | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h)
          · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨q, lt_of_lt_of_le hq hjr, rfl⟩))
          · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨q, lt_of_lt_of_le hq hjr, rfl⟩))
        obtain ⟨τ', hτ', hτ'eq⟩ := (onOpenSeg_iff _ _ _).mp hopen_e'
        obtain ⟨w, hw, hwz⟩ := (onOpenSeg_iff _ _ _).mp hopen_e
        exact hm_stub r e he_prev_r τ' ⟨hτ'.1, hτ'.2.le⟩
          ((onClosedSeg_iff _ _ _).mpr ⟨w, ⟨hw.1.le, hw.2.le⟩, hwz.trans hτ'eq.symm⟩)
      · have hlt : j.val < r.val := by
          rcases eq_or_lt_of_le hjr with heq | hlt
          · exact absurd (congrArg (fun k => (m k, (ends k).2)) (Fin.ext heq).symm) hne_ch
          · exact hlt
        have hch_prev_r : (m j, (ends j).2) ∈ prevSegs S₀ ends m r.val :=
          (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨j, hlt, rfl⟩))
        have he_prev_r : e ∈ prevSegs S₀ ends m r.val := by
          rcases (mem_prevSegs_iff _ _ _ _ _).mp he_prev with h | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h)
          · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨q, hq.trans hlt, rfl⟩))
          · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨q, hq.trans hlt, rfl⟩))
        have hc : cross2 ((ends j).2 - m j) (e.2 - e.1) ≠ 0 := by
          rw [cross2_antisymm]; exact neg_ne_zero.mpr hnp_e
        obtain ⟨w, _, hwz⟩ := (onOpenSeg_iff _ _ _).mp hopen_e
        have hli : crossPt j e = lineInter (m j) (ends j).2 e.1 e.2 :=
          segPt_eq_lineInter hc hwz.symm
        have hne_tr : lineInter (m j) (ends j).2 e.1 e.2 ≠ (ends r).2 := by
          rw [← hli]; exact fun h => hnotP (h ▸ (hallPts_mem r).2.1)
        obtain ⟨τ', _, hτ'eq⟩ := (onOpenSeg_iff _ _ _).mp hopen_e'
        have hcol : cross2 (lineInter (m j) (ends j).2 e.1 e.2 - (ends r).2)
            (m r - (ends r).2) = 0 := by
          rw [← hli, ← hτ'eq]
          have hsub : segPt (m r) (ends r).2 τ' - (ends r).2 = (1 - τ') • (m r - (ends r).2) := by
            rw [segPt_eq, Complex.real_smul, Complex.real_smul]; push_cast; ring
          rw [hsub, cross2_smul_left, cross2_self, mul_zero]
        exact hm_notriple r (m j, (ends j).2) hch_prev_r e he_prev_r hc hne_tr hcol
  have hcross_inj : ∀ j₁ j₂ : Fin t, ∀ e₁ ∈ crossSegs j₁, ∀ e₂ ∈ crossSegs j₂,
      crossPt j₁ e₁ = crossPt j₂ e₂ → j₁ = j₂ ∧ e₁ = e₂ := by
    intro j₁ j₂ e₁ he₁ e₂ he₂ heq
    have hnot_later_chord : ∀ (ja jb : Fin t) (ea : ℂ × ℂ),
        ja.val < jb.val → ea ∈ prevSegs S₀ ends m ja.val → (m jb, (ends jb).2) ≠ ea := by
      intro ja jb ea hlt hea h
      rw [← h] at hea
      rcases (mem_prevSegs_iff _ _ _ _ _).mp hea with hS | ⟨r, hr, hreq⟩ | ⟨r, hr, hreq⟩
      · exact hm_stub jb (m jb, (ends jb).2) ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl hS))
          1 ⟨zero_lt_one, le_rfl⟩
          ((onClosedSeg_iff _ _ _).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [segPt_zero, segPt_one]⟩)
      · have hm_eq : m jb = (ends r).1 := congrArg Prod.fst hreq
        exact hm_notV jb (hm_eq ▸ (hends_mem r).1)
      · have hrj : r = jb := by
          by_contra hne; exact hm_inj jb r (Ne.symm hne) (congrArg Prod.fst hreq)
        rw [hrj] at hr; omega
    by_cases hj : j₁ = j₂
    · subst hj
      refine ⟨rfl, ?_⟩
      by_contra hne
      obtain ⟨w, hw, hwz⟩ := (onOpenSeg_iff _ _ _).mp (hcross_param_spec j₁ e₂ he₂).2.1
      have hon : OnClosedSeg e₂.1 e₂.2 (crossPt j₁ e₁) :=
        (onClosedSeg_iff _ _ _).mpr ⟨w, ⟨hw.1.le, hw.2.le⟩, hwz.trans heq.symm⟩
      have hne_ch : e₂ ≠ (m j₁, (ends j₁).2) := fun hch => by
        have hnp := (hcross_param_spec j₁ e₂ he₂).2.2.1
        rw [hch, cross2_self] at hnp; exact hnp rfl
      exact hcross_not_otherSeg j₁ e₁ he₁ e₂ (hprev_sub_all j₁ (Finset.mem_filter.mp he₂).1)
        hne_ch (Ne.symm hne) hon
    · exfalso
      have hch_ne : (m j₂, (ends j₂).2) ≠ (m j₁, (ends j₁).2) := fun h =>
        hj (by by_contra hne; exact hm_inj j₂ j₁ (Ne.symm hne) (congrArg Prod.fst h))
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · have hon : OnClosedSeg (m j₂) (ends j₂).2 (crossPt j₁ e₁) := by
          rw [heq]
          exact (onClosedSeg_iff _ _ _).mpr
            ⟨_, ⟨(hcross_param_spec j₂ e₂ he₂).1.1.le, (hcross_param_spec j₂ e₂ he₂).1.2.le⟩, rfl⟩
        exact hcross_not_otherSeg j₁ e₁ he₁ (m j₂, (ends j₂).2) (hchord_mem_all j₂) hch_ne
          (hnot_later_chord j₁ j₂ e₁ hlt (Finset.mem_filter.mp he₁).1) hon
      · have hon : OnClosedSeg (m j₁) (ends j₁).2 (crossPt j₂ e₂) := by
          rw [← heq]
          exact (onClosedSeg_iff _ _ _).mpr
            ⟨_, ⟨(hcross_param_spec j₁ e₁ he₁).1.1.le, (hcross_param_spec j₁ e₁ he₁).1.2.le⟩, rfl⟩
        exact hcross_not_otherSeg j₂ e₂ he₂ (m j₁, (ends j₁).2) (hchord_mem_all j₁) hch_ne.symm
          (hnot_later_chord j₂ j₁ e₂ hgt (Finset.mem_filter.mp he₂).1) hon
  let Xall : Finset ℂ := (Finset.univ : Finset (Fin t)).biUnion fun j =>
    (crossSegs j).image (crossPt j)
  obtain ⟨δ_pt, hδ_pt, hsep_pt⟩ := exists_pos_sep_pts (Xall ∪ allPts)
  obtain ⟨δ_seg, hδ_seg, hsep_seg⟩ := exists_pos_sep_pts_segs (Xall ∪ allPts) allSegs
  have hlen_min : ∃ δ_len > 0, ∀ j : Fin t,
      δ_len ≤ ‖(ends j).2 - m j‖ ∧ δ_len ≤ ‖m j - (ends j).1‖ := by
    have h1 : ∀ S : Finset (Fin t), ∃ δ > 0, ∀ j ∈ S,
        δ ≤ ‖(ends j).2 - m j‖ ∧ δ ≤ ‖m j - (ends j).1‖ := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | @insert j S' _ ih =>
        obtain ⟨δ', hδ', h'⟩ := ih
        have hp1 : 0 < ‖(ends j).2 - m j‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hm_ne_ends j).2.symm)
        have hp2 : 0 < ‖m j - (ends j).1‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hm_ne_ends j).1)
        refine ⟨min δ' (min ‖(ends j).2 - m j‖ ‖m j - (ends j).1‖),
          lt_min hδ' (lt_min hp1 hp2), fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
            (min_le_right _ _).trans (min_le_right _ _)⟩
        · exact ⟨(min_le_left _ _).trans (h' k hk').1, (min_le_left _ _).trans (h' k hk').2⟩
    obtain ⟨δ, hδ, h⟩ := h1 Finset.univ
    exact ⟨δ, hδ, fun j => h j (Finset.mem_univ j)⟩
  obtain ⟨δ_len, hδ_len, hlen⟩ := hlen_min
  set r : ℝ := min (min δ_pt δ_seg) δ_len / 5 with hr_def
  have hr_pos : 0 < r := by
    have : 0 < min (min δ_pt δ_seg) δ_len := lt_min (lt_min hδ_pt hδ_seg) hδ_len
    rw [hr_def]; linarith
  have hr_lt_pt : 4 * r < δ_pt := by
    have : min (min δ_pt δ_seg) δ_len ≤ δ_pt := (min_le_left _ _).trans (min_le_left _ _)
    rw [hr_def]; linarith
  have hr_lt_seg : 4 * r < δ_seg := by
    have : min (min δ_pt δ_seg) δ_len ≤ δ_seg := (min_le_left _ _).trans (min_le_right _ _)
    rw [hr_def]; linarith
  have hr_lt_len : 4 * r < δ_len := by
    have : min (min δ_pt δ_seg) δ_len ≤ δ_len := min_le_right _ _
    rw [hr_def]; linarith
  have hsorted_exists : ∀ j : Fin t, ∃ L : List (ℂ × ℂ),
      (∀ e, e ∈ L ↔ e ∈ crossSegs j) ∧ L.length = (crossSegs j).card ∧ L.Nodup ∧
      L.Pairwise (fun e₁ e₂ =>
        crossParam (m j) (ends j).2 e₁.1 e₁.2 < crossParam (m j) (ends j).2 e₂.1 e₂.2) := by
    intro j
    refine exists_sorted_list_of_inj (crossSegs j)
      (fun e => crossParam (m j) (ends j).2 e.1 e.2) (fun e₁ he₁ e₂ he₂ heq => ?_)
    have hpt : crossPt j e₁ = crossPt j e₂ := by dsimp only [crossPt]; rw [heq]
    exact (hcross_inj j j e₁ he₁ e₂ he₂ hpt).2
  let sortedSegs (j : Fin t) : List (ℂ × ℂ) := (hsorted_exists j).choose
  have hsorted_mem : ∀ j e, e ∈ sortedSegs j ↔ e ∈ crossSegs j := fun j =>
    (hsorted_exists j).choose_spec.1
  have hsorted_len : ∀ j, (sortedSegs j).length = (crossSegs j).card := fun j =>
    (hsorted_exists j).choose_spec.2.1
  have hsorted_nodup : ∀ j, (sortedSegs j).Nodup := fun j =>
    (hsorted_exists j).choose_spec.2.2.1
  have hsorted_mono : ∀ j, (sortedSegs j).Pairwise (fun e₁ e₂ =>
      crossParam (m j) (ends j).2 e₁.1 e₁.2 < crossParam (m j) (ends j).2 e₂.1 e₂.2) := fun j =>
    (hsorted_exists j).choose_spec.2.2.2
  refine ⟨{
    m := m
    r := r
    δ_pt := δ_pt
    sortedSegs := sortedSegs
    r_pos := hr_pos
    four_r_lt_pt := hr_lt_pt
    four_r_lt_len := fun j => ⟨hr_lt_len.trans_le (hlen j).1, hr_lt_len.trans_le (hlen j).2⟩
    m_notV := hm_notV
    m_ne_ends := hm_ne_ends
    m_inj := hm_inj
    noncol := hm_noncol
    L1 := hm_L1
    L2 := hm_L2
    stub_avoid := hm_stub
    nonpar := hm_nonpar
    mem_sortedSegs := fun j e => by rw [hsorted_mem, Finset.mem_filter]
    len_sortedSegs_le := fun j => by rw [hsorted_len]; exact hcross_card j
    nodup_sortedSegs := hsorted_nodup
    allSegs_ne := hallSegs_ne
    cross_spec := fun j e he => by
      have h := hcross_param_spec j e ((hsorted_mem j e).mp he)
      exact ⟨h.1, h.2.1⟩
    cross_inj := fun j₁ j₂ e₁ e₂ h1 h2 =>
      hcross_inj j₁ j₂ e₁ ((hsorted_mem j₁ e₁).mp h1) e₂ ((hsorted_mem j₂ e₂).mp h2)
    cross_dist_pt := fun j e he p hp => by
      have he' := (hsorted_mem j e).mp he
      exact hsep_pt _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨e, he', rfl⟩⟩))
        p (Finset.mem_union_right _ hp) (fun h => hcross_not_allPts j e he' (h ▸ hp))
    ball_avoid_seg := fun j e he e' he' hne1 hne2 z hz => by
      have he_m := (hsorted_mem j e).mp he
      exact hsep_seg (crossPt j e)
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨e, he_m, rfl⟩⟩))
        e' he' (hcross_not_otherSeg j e he_m e' he' hne1 hne2) z (by linarith)
    ball_disj := fun j₁ j₂ e₁ e₂ h1 h2 hne z hz₁ hz₂ => by
      have h1' := (hsorted_mem j₁ e₁).mp h1
      have h2' := (hsorted_mem j₂ e₂).mp h2
      have hne_pt : crossPt j₁ e₁ ≠ crossPt j₂ e₂ := fun h => by
        obtain ⟨a, b⟩ := hcross_inj j₁ j₂ e₁ h1' e₂ h2' h
        exact hne.elim (fun hj => hj a) (fun he => he b)
      have hdist : δ_pt ≤ ‖crossPt j₁ e₁ - crossPt j₂ e₂‖ :=
        hsep_pt _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j₁, Finset.mem_univ j₁, Finset.mem_image.mpr ⟨e₁, h1', rfl⟩⟩))
          _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j₂, Finset.mem_univ j₂, Finset.mem_image.mpr ⟨e₂, h2', rfl⟩⟩))
          hne_pt
      have htri : ‖crossPt j₁ e₁ - crossPt j₂ e₂‖ ≤
          ‖crossPt j₁ e₁ - z‖ + ‖z - crossPt j₂ e₂‖ := norm_sub_le_norm_sub_add_norm_sub _ z _
      rw [norm_sub_rev (crossPt j₁ e₁) z] at htri
      linarith
    param_gap := fun j => by
      have hlen_pos : 0 < ‖(ends j).2 - m j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hm_ne_ends j).2.symm)
      constructor
      · intro q
        set e := (sortedSegs j)[q]
        have he_mem : e ∈ crossSegs j := (hsorted_mem j e).mp (List.getElem_mem _)
        have hτ := (hcross_param_spec j e he_mem).1
        have hm_dist : δ_pt ≤ ‖crossPt j e - m j‖ :=
          hsep_pt _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨e, he_mem, rfl⟩⟩))
            (m j) (Finset.mem_union_right _ (hallPts_mem j).2.2)
            (fun h => hcross_not_allPts j e he_mem (h ▸ (hallPts_mem j).2.2))
        have ht_dist : δ_pt ≤ ‖crossPt j e - (ends j).2‖ :=
          hsep_pt _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨e, he_mem, rfl⟩⟩))
            (ends j).2 (Finset.mem_union_right _ (hallPts_mem j).2.1)
            (fun h => hcross_not_allPts j e he_mem (h ▸ (hallPts_mem j).2.1))
        have h1 : ‖crossPt j e - m j‖ =
            crossParam (m j) (ends j).2 e.1 e.2 * ‖(ends j).2 - m j‖ := by
          have := norm_segPt_sub_segPt (m j) (ends j).2 (crossParam (m j) (ends j).2 e.1 e.2) 0
          rw [segPt_zero, sub_zero, abs_of_pos hτ.1] at this; exact this
        have h2 : ‖crossPt j e - (ends j).2‖ =
            (1 - crossParam (m j) (ends j).2 e.1 e.2) * ‖(ends j).2 - m j‖ := by
          have := norm_segPt_sub_segPt (m j) (ends j).2 (crossParam (m j) (ends j).2 e.1 e.2) 1
          rw [segPt_one, abs_of_neg (by linarith [hτ.2])] at this; linarith
        constructor
        · rw [mul_div_assoc', div_lt_iff₀ hlen_pos]; linarith
        · rw [mul_div_assoc', ← lt_sub_iff_add_lt', div_lt_iff₀ hlen_pos]; linarith
      · intro q₁ q₂ hlt
        set e₁ := (sortedSegs j)[q₁]
        set e₂ := (sortedSegs j)[q₂]
        have he₁ : e₁ ∈ crossSegs j := (hsorted_mem j e₁).mp (List.getElem_mem _)
        have he₂ : e₂ ∈ crossSegs j := (hsorted_mem j e₂).mp (List.getElem_mem _)
        have hτ_lt : crossParam (m j) (ends j).2 e₁.1 e₁.2 <
            crossParam (m j) (ends j).2 e₂.1 e₂.2 :=
          List.pairwise_iff_getElem.mp (hsorted_mono j) q₁.val q₂.val q₁.isLt q₂.isLt hlt
        have hne_pt : crossPt j e₁ ≠ crossPt j e₂ := fun h =>
          Nat.ne_of_lt hlt (congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp (hsorted_nodup j))
              (hcross_inj j j e₁ he₁ e₂ he₂ h).2))
        have hdist : δ_pt ≤ ‖crossPt j e₁ - crossPt j e₂‖ :=
          hsep_pt _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩⟩))
            _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩⟩))
            hne_pt
        have hnorm : ‖crossPt j e₁ - crossPt j e₂‖ =
            (crossParam (m j) (ends j).2 e₂.1 e₂.2 - crossParam (m j) (ends j).2 e₁.1 e₁.2) *
              ‖(ends j).2 - m j‖ := by
          have := norm_segPt_sub_segPt (m j) (ends j).2
            (crossParam (m j) (ends j).2 e₁.1 e₁.2) (crossParam (m j) (ends j).2 e₂.1 e₂.2)
          rw [abs_of_neg (by linarith)] at this; linarith
        rw [mul_div_assoc', ← lt_sub_iff_add_lt', div_lt_iff₀ hlen_pos]; linarith
  }⟩

end Papers.arxiv_2308_10600
