module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.ConvexGeometry
import Papers.arxiv_2303_00147.PathLower

/-!
# Nonlinearity Separation for Non-Crossing Paths and Hamiltonian Paths (Section 5)

Formalizes the convex-position exact counting formulas and Theorem 5.1 of David Eppstein's
*"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"* (`arXiv:2303.00147`,
Section 5, lines 587–608), together with the formal refutation of the literal printed form of
Lemma `lem:path-upper` (missing the `+ 1` term inside `k * (log(n / (k + 1)) + 1)`):

* `parabolaPt`, `parabolaSet`: convex `n`-gon `{(k, k^2) | k < n}` on the unit parabola.
* `numNoncrossingHamPaths_parabolaImage` & `numNoncrossingHamPaths_parabolaSet`: exact count
  `#ham(parabolaSet n) = n * 2 ^ (n - 3)` for `3 ≤ n` (`= 1` for `n = 1, 2`).
* `four_mul_numNoncrossingPaths_parabolaSet`: exact count
  `4 * #path(parabolaSet n) = n * (3 ^ (n - 1) + 3)` for `1 ≤ n`.
* `exists_paths_ge_ham_pow_log2_3` (**Theorem 5.1**): for every `ε > 0` and `N : ℕ`, there exists
  `S` of size `≥ N` with `#path(S) ≥ (#ham(S)) ^ (log 3 / log 2 - ε)` and both `#ham(S)` and
  `#path(S)` exponential in `|S|`.
* `path_upper_literal_counterexample`: refutes the literal printed form of Lemma `lem:path-upper`
  without the `+ 1` term on `parabolaSet n`.

## Main definitions

* `parabolaPt`: point `(k, k^2)` in `ℝ²`.
* `parabolaSet`: `n`-point convex configuration `{parabolaPt k | k < n}`.
* `nextCyclic`, `prevCyclic`: cyclic successor and predecessor on a finite set of natural numbers.
* `isParabolaHamPath`: combinatorial characterization of directed non-crossing Hamiltonian paths on
  parabola subsets.

## Main results

* `numNoncrossingHamPaths_parabolaSet`
* `four_mul_numNoncrossingPaths_parabolaSet`
* `exists_paths_ge_ham_pow_log2_3`
* `path_upper_literal_counterexample`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Parabola Convex-Position Point Sets and Crossing Characterization -/

/-- The `k`-th point `(k, k^2)` on the unit parabola in `ℝ²`. -/
def parabolaPt (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(k : ℝ), ((k : ℝ) ^ 2)]

/-- Coordinate evaluation for `parabolaPt`. -/
theorem parabolaPt_apply_zero (k : ℕ) : parabolaPt k 0 = (k : ℝ) := by
  unfold parabolaPt; rfl

/-- Second-coordinate evaluation for `parabolaPt`. -/
theorem parabolaPt_apply_one (k : ℕ) : parabolaPt k 1 = (k : ℝ) ^ 2 := by
  unfold parabolaPt; rfl

/-- `parabolaPt` is injective. -/
theorem parabolaPt_injective : Function.Injective parabolaPt := by
  intro i j h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  rw [parabolaPt_apply_zero, parabolaPt_apply_zero] at h0
  exact_mod_cast h0

/-- Vandermonde orientation identity on `parabolaPt`:
`orient2D (parabolaPt i) (parabolaPt j) (parabolaPt k) = (j - i) * (k - i) * (k - j)`. -/
theorem orient2D_parabolaPt (i j k : ℕ) :
    orient2D (parabolaPt i) (parabolaPt j) (parabolaPt k) =
      ((j : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)) * ((k : ℝ) - (j : ℝ)) := by
  rw [orient2D_eq, parabolaPt_apply_zero, parabolaPt_apply_zero, parabolaPt_apply_zero,
    parabolaPt_apply_one, parabolaPt_apply_one, parabolaPt_apply_one]
  ring

/-- Three distinct parabola points are never collinear (`orient2D ≠ 0`). -/
theorem orient2D_parabolaPt_ne_zero {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orient2D (parabolaPt i) (parabolaPt j) (parabolaPt k) ≠ 0 := by
  rw [orient2D_parabolaPt]
  have h1 : (j : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij.symm)
  have h2 : (k : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik.symm)
  have h3 : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- No parabola point lies in the open segment between two other parabola points. -/
theorem parabolaPt_notMem_openSegment {a b c : ℕ} (hab : a ≠ b) :
    parabolaPt c ∉ openSegment ℝ (parabolaPt a) (parabolaPt b) := by
  intro hmem
  by_cases hca : c = a
  · subst hca; exact left_notMem_openSegment_of_ne (fun h ↦ hab (parabolaPt_injective h)) hmem
  by_cases hcb : c = b
  · subst hcb; exact right_notMem_openSegment_of_ne (fun h ↦ hab (parabolaPt_injective h)) hmem
  rcases hmem with ⟨t₁, t₂, _, _, hsum, hcomb⟩
  have h0 : orient2D (parabolaPt a) (parabolaPt b) (parabolaPt c) = 0 := by
    rw [← hcomb, orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
  exact orient2D_parabolaPt_ne_zero hab (Ne.symm hca) (Ne.symm hcb) h0

/-- The `n`-point convex configuration `{parabolaPt 0, ..., parabolaPt (n - 1)}`. -/
noncomputable def parabolaSet (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range n).image parabolaPt

/-- Explicit `Finset.image` formula for `parabolaSet n`. -/
theorem parabolaSet_eq (n : ℕ) :
    parabolaSet n = (Finset.range n).image parabolaPt := by
  unfold parabolaSet; rfl

/-- Membership characterization for `parabolaSet n`. -/
theorem mem_parabolaSet_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ parabolaSet n ↔ ∃ k < n, parabolaPt k = p := by
  rw [parabolaSet_eq, Finset.mem_image]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, Finset.mem_range.mp hk, h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, Finset.mem_range.mpr hk, h⟩⟩

/-- Cardinality of `parabolaSet n` is `n`. -/
theorem card_parabolaSet (n : ℕ) : (parabolaSet n).card = n := by
  unfold parabolaSet
  rw [Finset.card_image_of_injective _ parabolaPt_injective, Finset.card_range]

/-- For `2 ≤ n`, `offline (parabolaSet n) = n - 2`. -/
theorem offline_parabolaSet {n : ℕ} (hn : 2 ≤ n) : offline (parabolaSet n) = n - 2 := by
  classical
  have hle : offline (parabolaSet n) ≤ n - 2 := by
    let p0 := parabolaPt 0
    let p1 := parabolaPt 1
    have hp0 : p0 ∈ parabolaSet n :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hp1 : p1 ∈ parabolaSet n :=
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
    have hsub : ({p0, p1} : Finset _) ⊆ parabolaSet n := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcol : Collinear ℝ ((parabolaSet n \ (parabolaSet n \ {p0, p1}) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [Finset.sdiff_sdiff_eq_self hsub, Finset.coe_pair]; exact collinear_pair ℝ p0 p1
    have h1 := offline_le_card_of_collinear (Finset.sdiff_subset (t := {p0, p1})) hcol
    have hp01 : p0 ≠ p1 := fun h ↦ by have := parabolaPt_injective h; omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_parabolaSet,
      Finset.card_pair hp01] at h1
    exact h1
  have hge : n - 2 ≤ offline (parabolaSet n) := by
    obtain ⟨K, hKS, hKcard, hcol⟩ := exists_subset_card_offline (parabolaSet n)
    have hcard_le2 : (parabolaSet n \ K).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx₁).1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx₂).1
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx₃).1
      have h0 : orient2D (parabolaPt i) (parabolaPt j) (parabolaPt k) = 0 :=
        (collinear_triple_iff_orient2D_eq_zero _ _ _).mp (hcol.subset (by
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr (by assumption)))
      exact orient2D_parabolaPt_ne_zero (fun h ↦ h12 (by rw [h]))
        (fun h ↦ h13 (by rw [h])) (fun h ↦ h23 (by rw [h])) h0
    have hdiff := Finset.card_sdiff (s := K) (t := parabolaSet n)
    rw [Finset.inter_eq_left.mpr hKS, card_parabolaSet, hKcard] at hdiff
    omega
  omega

/-- Two strictly interleaving chords `(a, b)` and `(c, d)` (`a < c < b < d`) on the parabola
cross in their open segments, hence fail `SegmentsNoncrossing`. -/
theorem not_segmentsNoncrossing_parabolaPt_of_interleave {a b c d : ℕ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) :
    ¬ SegmentsNoncrossing (parabolaPt a) (parabolaPt b) (parabolaPt c) (parabolaPt d) := by
  intro hnc
  have har_cr : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
  have hcr_br : (c : ℝ) < (b : ℝ) := by exact_mod_cast hcb
  have hbr_dr : (b : ℝ) < (d : ℝ) := by exact_mod_cast hbd
  let ar : ℝ := (a : ℝ)
  let br : ℝ := (b : ℝ)
  let cr : ℝ := (c : ℝ)
  let dr : ℝ := (d : ℝ)
  have hP : 0 < (cr - ar) * (dr - ar) := mul_pos (by linarith) (by linarith)
  have hQ : 0 < (br - cr) * (dr - br) := mul_pos (by linarith) (by linarith)
  have hR : 0 < (br - cr) * (cr - ar) := mul_pos (by linarith) (by linarith)
  have hS : 0 < (dr - br) * (dr - ar) := mul_pos (by linarith) (by linarith)
  let D1 : ℝ := (cr - ar) * (dr - ar) + (br - cr) * (dr - br)
  let D2 : ℝ := (br - cr) * (cr - ar) + (dr - br) * (dr - ar)
  have hD1_pos : 0 < D1 := by dsimp only [D1]; linarith
  have hD2_pos : 0 < D2 := by dsimp only [D2]; linarith
  let s : ℝ := ((cr - ar) * (dr - ar)) / D1
  let t : ℝ := ((br - cr) * (cr - ar)) / D2
  have hs0 : 0 < s := div_pos hP hD1_pos
  have hs1 : s < 1 := (div_lt_one hD1_pos).mpr (by dsimp only [D1]; linarith)
  have ht0 : 0 < t := div_pos hR hD2_pos
  have ht1 : t < 1 := (div_lt_one hD2_pos).mpr (by dsimp only [D2]; linarith)
  let z : EuclideanSpace ℝ (Fin 2) := (1 - s) • parabolaPt a + s • parabolaPt b
  have hz_eq : z = (1 - t) • parabolaPt c + t • parabolaPt d := by
    have h1s : 1 - s = ((br - cr) * (dr - br)) / D1 := by
      dsimp only [s, D1]; rw [one_sub_div hD1_pos.ne']; congr 1; ring
    have h1t : 1 - t = ((dr - br) * (dr - ar)) / D2 := by
      dsimp only [t, D2]; rw [one_sub_div hD2_pos.ne']; congr 1; ring
    apply eq_of_coord_eq
    · simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parabolaPt_apply_zero]
      change (1 - s) * ar + s * br = (1 - t) * cr + t * dr
      rw [h1s, h1t]; dsimp only [s, t]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_div_iff hD1_pos.ne' hD2_pos.ne']
      dsimp only [D1, D2]; ring
    · simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parabolaPt_apply_one]
      change (1 - s) * ar ^ 2 + s * br ^ 2 = (1 - t) * cr ^ 2 + t * dr ^ 2
      rw [h1s, h1t]; dsimp only [s, t]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_div_iff hD1_pos.ne' hD2_pos.ne']
      dsimp only [D1, D2]; ring
  have hz_op1 : z ∈ openSegment ℝ (parabolaPt a) (parabolaPt b) :=
    ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩
  have hz_op2 : z ∈ openSegment ℝ (parabolaPt c) (parabolaPt d) :=
    ⟨1 - t, t, by linarith, ht0, by ring, hz_eq.symm⟩
  have hmem := (segmentsNoncrossing_iff.mp hnc)
    ⟨openSegment_subset_segment ℝ _ _ hz_op1, openSegment_subset_segment ℝ _ _ hz_op2⟩
  rcases hmem.1 with h | h
  · exact left_notMem_openSegment_of_ne (fun he ↦ by have := parabolaPt_injective he; omega)
      (h ▸ hz_op1)
  · exact right_notMem_openSegment_of_ne (fun he ↦ by have := parabolaPt_injective he; omega)
      (h ▸ hz_op1)

/-- Helper: two parabola segments separated by one of their supporting lines are non-crossing. -/
private theorem segmentsNoncrossing_of_same_side {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (hside : (0 ≤ orient2D (parabolaPt a) (parabolaPt b) (parabolaPt c) ∧
        0 ≤ orient2D (parabolaPt a) (parabolaPt b) (parabolaPt d)) ∨
      (orient2D (parabolaPt a) (parabolaPt b) (parabolaPt c) ≤ 0 ∧
        orient2D (parabolaPt a) (parabolaPt b) (parabolaPt d) ≤ 0))
    (hnot_same : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    SegmentsNoncrossing (parabolaPt a) (parabolaPt b) (parabolaPt c) (parabolaPt d) := by
  rw [segmentsNoncrossing_iff]
  intro z ⟨hz1, hz2⟩
  have hz0 : orient2D (parabolaPt a) (parabolaPt b) z = 0 := by
    rcases hz1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
    rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
  have hz_end2 : z = parabolaPt c ∨ z = parabolaPt d := by
    by_contra hnot; push Not at hnot
    have hop : z ∈ openSegment ℝ (parabolaPt c) (parabolaPt d) :=
      (mem_segment_iff_open_or_end.mp hz2).resolve_right
        (fun h ↦ h.elim hnot.1 hnot.2)
    rcases hop with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    rw [orient2D_combo _ _ _ _ hsum] at hz0
    have hc0 : orient2D (parabolaPt a) (parabolaPt b) (parabolaPt c) = 0 := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    have hd0 : orient2D (parabolaPt a) (parabolaPt b) (parabolaPt d) = 0 := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    have hc_ab : c = a ∨ c = b := by
      by_contra hn; push Not at hn
      exact orient2D_parabolaPt_ne_zero hab (Ne.symm hn.1) (Ne.symm hn.2) hc0
    have hd_ab : d = a ∨ d = b := by
      by_contra hn; push Not at hn
      exact orient2D_parabolaPt_ne_zero hab (Ne.symm hn.1) (Ne.symm hn.2) hd0
    rcases hc_ab with rfl | rfl <;> rcases hd_ab with rfl | rfl
    · exact hcd rfl
    · exact hnot_same (Or.inl ⟨rfl, rfl⟩)
    · exact hnot_same (Or.inr ⟨rfl, rfl⟩)
    · exact hcd rfl
  refine ⟨?_, hz_end2⟩
  rcases hz_end2 with rfl | rfl
  · exact (mem_segment_iff_open_or_end.mp hz1).resolve_left (parabolaPt_notMem_openSegment hab)
  · exact (mem_segment_iff_open_or_end.mp hz1).resolve_left (parabolaPt_notMem_openSegment hab)

/-- If `a` is consecutive to `b` in cyclic order on `s` (i.e., either no element of `s` lies
strictly between `min a b` and `max a b`, or every element of `s` lies in `[min a b, max a b]`),
then `(parabolaPt a, parabolaPt b)` is non-crossing with every other chord `(parabolaPt c,
parabolaPt d)` of `s`. -/
theorem segmentsNoncrossing_parabolaPt_of_cyclic_adj {s : Finset ℕ} {a b c d : ℕ}
    (hab : a ≠ b) (hcd : c ≠ d) (hc : c ∈ s) (hd : d ∈ s)
    (hnot_same : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hadj : (∀ x ∈ s, ¬ (min a b < x ∧ x < max a b)) ∨
      (∀ x ∈ s, min a b ≤ x ∧ x ≤ max a b)) :
    SegmentsNoncrossing (parabolaPt a) (parabolaPt b) (parabolaPt c) (parabolaPt d) := by
  have hsign : ∀ x ∈ s,
      (min a b < x ∧ x < max a b → orient2D (parabolaPt (min a b)) (parabolaPt (max a b))
        (parabolaPt x) < 0) ∧
      (x ≤ min a b ∨ max a b ≤ x → 0 ≤ orient2D (parabolaPt (min a b)) (parabolaPt (max a b))
        (parabolaPt x)) := by
    intro x _
    let u := min a b
    let v := max a b
    have huv : u < v := by dsimp only [u, v]; omega
    have hlt : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
    change (u < x ∧ x < v → orient2D (parabolaPt u) (parabolaPt v) (parabolaPt x) < 0) ∧
      (x ≤ u ∨ v ≤ x → 0 ≤ orient2D (parabolaPt u) (parabolaPt v) (parabolaPt x))
    rw [orient2D_parabolaPt]
    constructor
    · rintro ⟨h1, h2⟩
      have h1r : (u : ℝ) < (x : ℝ) := by exact_mod_cast h1
      have h2r : (x : ℝ) < (v : ℝ) := by exact_mod_cast h2
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h1r)]
    · rintro (h1 | h2)
      · have h1r : (x : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
        have h2r : (x : ℝ) ≤ (v : ℝ) := le_trans h1r hlt.le
        nlinarith [mul_nonneg (sub_nonneg.mpr h1r) (sub_nonneg.mpr h2r)]
      · have h2r : (v : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2
        have h1r : (u : ℝ) ≤ (x : ℝ) := le_trans hlt.le h2r
        nlinarith [mul_nonneg (sub_nonneg.mpr h1r) (sub_nonneg.mpr h2r)]
  have hside_mm : (0 ≤ orient2D (parabolaPt (min a b)) (parabolaPt (max a b)) (parabolaPt c) ∧
      0 ≤ orient2D (parabolaPt (min a b)) (parabolaPt (max a b)) (parabolaPt d)) ∨
    (orient2D (parabolaPt (min a b)) (parabolaPt (max a b)) (parabolaPt c) ≤ 0 ∧
      orient2D (parabolaPt (min a b)) (parabolaPt (max a b)) (parabolaPt d) ≤ 0) := by
    rcases hadj with hno | hall
    · left; constructor
      · exact (hsign c hc).2 (by have := hno c hc; omega)
      · exact (hsign d hd).2 (by have := hno d hd; omega)
    · right; constructor
      · have h := hall c hc
        by_cases h1 : min a b < c ∧ c < max a b
        · exact (hsign c hc).1 h1 |>.le
        · have heq : c = min a b ∨ c = max a b := by omega
          rcases heq with rfl | rfl <;> simp [orient2D_self_outer, orient2D_self_right]
      · have h := hall d hd
        by_cases h1 : min a b < d ∧ d < max a b
        · exact (hsign d hd).1 h1 |>.le
        · have heq : d = min a b ∨ d = max a b := by omega
          rcases heq with rfl | rfl <;> simp [orient2D_self_outer, orient2D_self_right]
  refine segmentsNoncrossing_of_same_side hab hcd ?_ hnot_same
  rcases le_total a b with hle | hle
  · rwa [min_eq_left hle, max_eq_right hle] at hside_mm
  · rw [min_eq_right hle, max_eq_left hle] at hside_mm
    have hsw1 : orient2D (parabolaPt a) (parabolaPt b) (parabolaPt c) =
        -orient2D (parabolaPt b) (parabolaPt a) (parabolaPt c) := by
      rw [orient2D_eq, orient2D_eq]; ring
    have hsw2 : orient2D (parabolaPt a) (parabolaPt b) (parabolaPt d) =
        -orient2D (parabolaPt b) (parabolaPt a) (parabolaPt d) := by
      rw [orient2D_eq, orient2D_eq]; ring
    rcases hside_mm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-! ### 2. Cyclic Successor/Predecessor and Exact Counting of Convex Hamiltonian Paths -/

/-- Cyclic successor of `x` in a finite set `s : Finset ℕ` (smallest element `> x`, wrapping to
`s.min'`, or `0` if `s = ∅`). -/
def nextCyclic (s : Finset ℕ) (x : ℕ) : ℕ :=
  let gt := s.filter (fun y ↦ x < y)
  if hgt : gt.Nonempty then gt.min' hgt
  else if hs : s.Nonempty then s.min' hs else 0

/-- Cyclic predecessor of `x` in a finite set `s : Finset ℕ` (largest element `< x`, wrapping to
`s.max'`, or `0` if `s = ∅`). -/
def prevCyclic (s : Finset ℕ) (x : ℕ) : ℕ :=
  let lt := s.filter (fun y ↦ y < x)
  if hlt : lt.Nonempty then lt.max' hlt
  else if hs : s.Nonempty then s.max' hs else 0

/-- `nextCyclic s x` lies in `s.erase x` whenever `2 ≤ s.card` and `x ∈ s`. -/
theorem nextCyclic_mem_erase {s : Finset ℕ} {x : ℕ} (hs2 : 2 ≤ s.card) (hx : x ∈ s) :
    nextCyclic s x ∈ s.erase x := by
  unfold nextCyclic; dsimp only
  have hs : s.Nonempty := ⟨x, hx⟩
  by_cases hgt : (s.filter (fun y ↦ x < y)).Nonempty
  · simp only [hgt, ↓reduceDIte]
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
    exact Finset.mem_erase.mpr ⟨by omega, hm.1⟩
  · simp only [hgt, hs, ↓reduceDIte]
    have hmin_mem := Finset.min'_mem s hs
    have hne : s.min' hs ≠ x := by
      intro heq
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) x
      have hle : x ≤ y := heq ▸ Finset.min'_le s y hy
      exact hgt ⟨y, Finset.mem_filter.mpr ⟨hy, by omega⟩⟩
    exact Finset.mem_erase.mpr ⟨hne, hmin_mem⟩

/-- `prevCyclic s x` lies in `s.erase x` whenever `2 ≤ s.card` and `x ∈ s`. -/
theorem prevCyclic_mem_erase {s : Finset ℕ} {x : ℕ} (hs2 : 2 ≤ s.card) (hx : x ∈ s) :
    prevCyclic s x ∈ s.erase x := by
  unfold prevCyclic; dsimp only
  have hs : s.Nonempty := ⟨x, hx⟩
  by_cases hlt : (s.filter (fun y ↦ y < x)).Nonempty
  · simp only [hlt, ↓reduceDIte]
    have hm := Finset.mem_filter.mp (Finset.max'_mem _ hlt)
    exact Finset.mem_erase.mpr ⟨by omega, hm.1⟩
  · simp only [hlt, hs, ↓reduceDIte]
    have hmax_mem := Finset.max'_mem s hs
    have hne : s.max' hs ≠ x := by
      intro heq
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) x
      have hle : y ≤ x := heq ▸ Finset.le_max' s y hy
      exact hlt ⟨y, Finset.mem_filter.mpr ⟨hy, by omega⟩⟩
    exact Finset.mem_erase.mpr ⟨hne, hmax_mem⟩

/-- For `3 ≤ s.card` and `x ∈ s`, `nextCyclic s x ≠ prevCyclic s x`. -/
theorem nextCyclic_ne_prevCyclic {s : Finset ℕ} {x : ℕ} (hs3 : 3 ≤ s.card) (hx : x ∈ s) :
    nextCyclic s x ≠ prevCyclic s x := by
  unfold nextCyclic prevCyclic
  have hs : s.Nonempty := ⟨x, hx⟩
  by_cases hgt : (s.filter (fun y ↦ x < y)).Nonempty <;>
  by_cases hlt : (s.filter (fun y ↦ y < x)).Nonempty
  · simp only [hgt, hlt, ↓reduceDIte]
    have h1 := (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
    have h2 := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
    omega
  · simp only [hgt, hlt, hs, ↓reduceDIte]
    intro heq
    have hmin_le : ∀ y ∈ s.erase x, s.max' hs ≤ y := fun y hy ↦ by
      obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
      have hnotlt : ¬ (y < x) := fun h ↦ hlt ⟨y, Finset.mem_filter.mpr ⟨hys, h⟩⟩
      rw [← heq]
      exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hys, by omega⟩)
    have hsub : s ⊆ {x, s.max' hs} := fun y hy ↦ by
      by_cases hyx : y = x
      · simp [hyx]
      · have h1 := hmin_le y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        have h2 := Finset.le_max' s y hy
        simp [show y = s.max' hs by omega]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp at this; omega
  · simp only [hgt, hlt, hs, ↓reduceDIte]
    intro heq
    have hmax_ge : ∀ y ∈ s.erase x, y ≤ s.min' hs := fun y hy ↦ by
      obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
      have hnotgt : ¬ (x < y) := fun h ↦ hgt ⟨y, Finset.mem_filter.mpr ⟨hys, h⟩⟩
      rw [heq]
      exact Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hys, by omega⟩)
    have hsub : s ⊆ {x, s.min' hs} := fun y hy ↦ by
      by_cases hyx : y = x
      · simp [hyx]
      · have h1 := hmax_ge y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        have h2 := Finset.min'_le s y hy
        simp [show y = s.min' hs by omega]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp at this; omega
  · exfalso
    have hsub : s ⊆ {x} := fun y hy ↦ by
      have h1 : ¬ (x < y) := fun h ↦ hgt ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩
      have h2 : ¬ (y < x) := fun h ↦ hlt ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩
      simp [show y = x by omega]
    have := Finset.card_le_card hsub; simp at this; omega

/-- Cyclic adjacency characterization: for `2 ≤ s.card` and `x, y ∈ s` with `x ≠ y`,
`y = nextCyclic s x ∨ y = prevCyclic s x` iff `(x, y)` does not separate `s` into two nonempty
sides. -/
theorem eq_nextCyclic_or_prevCyclic_iff {s : Finset ℕ} {x y : ℕ} (_hs2 : 2 ≤ s.card)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    (y = nextCyclic s x ∨ y = prevCyclic s x) ↔
      (∀ z ∈ s, ¬ (min x y < z ∧ z < max x y)) ∨ (∀ z ∈ s, min x y ≤ z ∧ z ≤ max x y) := by
  have hs : s.Nonempty := ⟨x, hx⟩
  constructor
  · rintro (rfl | rfl)
    · by_cases hgt : (s.filter (fun w ↦ x < w)).Nonempty
      · have hval : nextCyclic s x = (s.filter (fun w ↦ x < w)).min' hgt := by
          unfold nextCyclic; simp only [hgt, ↓reduceDIte]
        left; intro z hz ⟨h1, h2⟩
        have hgt_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
        have hle := Finset.min'_le (s.filter (fun w ↦ x < w)) z
          (Finset.mem_filter.mpr ⟨hz, by omega⟩)
        omega
      · have hval : nextCyclic s x = s.min' hs := by
          unfold nextCyclic; simp only [hgt, hs, ↓reduceDIte]
        right; intro z hz
        have hnotgt : ¬ (x < z) := fun h ↦ hgt ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩
        have hmin := Finset.min'_le s z hz
        have hmin_x := Finset.min'_le s x hx
        omega
    · by_cases hlt : (s.filter (fun w ↦ w < x)).Nonempty
      · have hval : prevCyclic s x = (s.filter (fun w ↦ w < x)).max' hlt := by
          unfold prevCyclic; simp only [hlt, ↓reduceDIte]
        left; intro z hz ⟨h1, h2⟩
        have hlt_mem := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
        have hge := Finset.le_max' (s.filter (fun w ↦ w < x)) z
          (Finset.mem_filter.mpr ⟨hz, by omega⟩)
        omega
      · have hval : prevCyclic s x = s.max' hs := by
          unfold prevCyclic; simp only [hlt, hs, ↓reduceDIte]
        right; intro z hz
        have hnotlt : ¬ (z < x) := fun h ↦ hlt ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩
        have hmax := Finset.le_max' s z hz
        have hmax_x := Finset.le_max' s x hx
        omega
  · rintro (hno | hall)
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · left; unfold nextCyclic
        have hne : (s.filter (fun w ↦ x < w)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩
        simp only [hne, ↓reduceDIte]
        have h1 := Finset.min'_le (s.filter (fun w ↦ x < w)) y (Finset.mem_filter.mpr ⟨hy, hlt⟩)
        have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        have hnot := hno _ hm.1
        omega
      · right; unfold prevCyclic
        have hne : (s.filter (fun w ↦ w < x)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hgt⟩⟩
        simp only [hne, ↓reduceDIte]
        have h1 := Finset.le_max' (s.filter (fun w ↦ w < x)) y (Finset.mem_filter.mpr ⟨hy, hgt⟩)
        have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hnot := hno _ hm.1
        omega
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · right; unfold prevCyclic
        have hnotlt : ¬ (s.filter (fun w ↦ w < x)).Nonempty := by
          rintro ⟨z, hz⟩; obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
          have := hall z hzs; omega
        simp only [hnotlt, hs, ↓reduceDIte]
        have h1 := Finset.le_max' s y hy
        have h2 := hall (s.max' hs) (Finset.max'_mem s hs)
        omega
      · left; unfold nextCyclic
        have hnotgt : ¬ (s.filter (fun w ↦ x < w)).Nonempty := by
          rintro ⟨z, hz⟩; obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
          have := hall z hzs; omega
        simp only [hnotgt, hs, ↓reduceDIte]
        have h1 := Finset.min'_le s y hy
        have h2 := hall (s.min' hs) (Finset.min'_mem s hs)
        omega

/-- Combinatorial predicate for a directed non-crossing Hamiltonian path on `s.image parabolaPt`. -/
def isParabolaHamPath (s : Finset ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ l.toFinset = s ∧
  ∀ (i j : ℕ) (hi : i + 1 < l.length) (hj : j + 1 < l.length), i ≠ j →
    SegmentsNoncrossing (parabolaPt l[i]) (parabolaPt l[i + 1])
      (parabolaPt l[j]) (parabolaPt l[j + 1])

/-- Characterization of `isParabolaHamPath`. -/
theorem isParabolaHamPath_iff {s : Finset ℕ} {l : List ℕ} :
    isParabolaHamPath s l ↔
      l.Nodup ∧ l.toFinset = s ∧
      ∀ (i j : ℕ) (hi : i + 1 < l.length) (hj : j + 1 < l.length), i ≠ j →
        SegmentsNoncrossing (parabolaPt l[i]) (parabolaPt l[i + 1])
          (parabolaPt l[j]) (parabolaPt l[j + 1]) := Iff.rfl

/-- Equivalence between `isParabolaHamPath s l` and
`IsHamiltonianPathSeq (s.image parabolaPt) (l.map parabolaPt)`. -/
theorem isHamiltonianPathSeq_map_parabolaPt_iff {s : Finset ℕ} (hs : s.Nonempty) (l : List ℕ) :
    IsHamiltonianPathSeq (s.image parabolaPt) (l.map parabolaPt) ↔ isParabolaHamPath s l := by
  rw [isHamiltonianPathSeq_iff, isNoncrossingPathSeq_iff, isParabolaHamPath]
  constructor
  · rintro ⟨hne, ⟨hnd, hmem, _, hseg⟩, hlen⟩
    have hl_nd : l.Nodup := (List.nodup_map_iff parabolaPt_injective).mp hnd
    have hl_sub : l.toFinset ⊆ s := fun x hx ↦ by
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp
        (hmem _ (List.mem_map_of_mem (List.mem_toFinset.mp hx)))
      rwa [parabolaPt_injective heq] at hy
    have hl_tf : l.toFinset = s := Finset.eq_of_subset_of_card_le hl_sub (by
      rw [List.toFinset_card_of_nodup hl_nd, ← List.length_map parabolaPt, hlen,
        Finset.card_image_of_injective _ parabolaPt_injective])
    refine ⟨hl_nd, hl_tf, fun i j hi hj hij ↦ ?_⟩
    have h := hseg i j (by simp [hi]) (by simp [hj]) hij
    simpa only [List.getElem_map] using h
  · rintro ⟨hl_nd, hl_tf, hseg⟩
    have hl_len : l.length = s.card := by rw [← hl_tf, List.toFinset_card_of_nodup hl_nd]
    have hne : l.map parabolaPt ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_map, List.length_nil, hl_len] at this
      exact (Finset.card_pos.mpr hs).ne' this
    refine ⟨hne, ⟨(List.nodup_map_iff parabolaPt_injective).mpr hl_nd, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact Finset.mem_image_of_mem _ (hl_tf ▸ List.mem_toFinset.mpr hx)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      rw [Set.disjoint_left]; intro p hp hpS
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hpS)
      have hne_ab : l[i]'(by omega) ≠ l[i + 1]'hi := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hl_nd).mp h; omega
      exact parabolaPt_notMem_openSegment hne_ab hp
    · intro i j hi hj hij
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map]
      exact hseg i j hi hj hij
    · rw [List.length_map, hl_len, Finset.card_image_of_injective _ parabolaPt_injective]

/-- One-step structural decomposition of directed non-crossing Hamiltonian paths on a parabola
subset: the first step from `x` MUST go to `nextCyclic s x` or `prevCyclic s x`, and the tail is
an arbitrary directed non-crossing Hamiltonian path of `s.erase x`. -/
theorem isParabolaHamPath_cons_cons_iff {s : Finset ℕ} {x y : ℕ} {rest : List ℕ}
    (hs2 : 2 ≤ s.card) (hx : x ∈ s) :
    isParabolaHamPath s (x :: y :: rest) ↔
      (y = nextCyclic s x ∨ y = prevCyclic s x) ∧ isParabolaHamPath (s.erase x) (y :: rest) := by
  constructor
  · rintro ⟨hnd, htf, hseg⟩
    have hx_not_tail : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
    have htail_nd : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have htail_tf : (y :: rest).toFinset = s.erase x := by
      ext z; simp only [List.mem_toFinset, Finset.mem_erase]
      constructor
      · intro hz
        exact ⟨fun h ↦ hx_not_tail (h ▸ hz),
          htf ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem x hz)⟩
      · rintro ⟨hzx, hzs⟩
        have hm := List.mem_toFinset.mp (htf.symm ▸ hzs)
        exact (List.mem_cons.mp hm).resolve_left hzx
    have hy_s : y ∈ s := htf ▸ List.mem_toFinset.mpr (by simp)
    have hxy : x ≠ y := fun h ↦ hx_not_tail (by simp [h])
    have htail_ham : isParabolaHamPath (s.erase x) (y :: rest) :=
      ⟨htail_nd, htail_tf, fun i j hi hj hij ↦
        hseg (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)⟩
    refine ⟨(eq_nextCyclic_or_prevCyclic_iff hs2 hx hy_s hxy).mpr ?_, htail_ham⟩
    -- If `(x, y)` had points on BOTH sides, `y :: rest` would cross `(x, y)`!
    by_contra hboth; push Not at hboth
    obtain ⟨⟨z₁, hz₁s, hz₁_in⟩, ⟨z₂, hz₂s, hz₂_out⟩⟩ := hboth
    have hz₁_t : z₁ ∈ y :: rest := List.mem_toFinset.mp
      (htail_tf.symm ▸ Finset.mem_erase.mpr ⟨by omega, hz₁s⟩)
    have hz₂_t : z₂ ∈ y :: rest := List.mem_toFinset.mp
      (htail_tf.symm ▸ Finset.mem_erase.mpr ⟨by omega, hz₂s⟩)
    -- Walk along `y :: rest`: partition elements by `min x y < w ∧ w < max x y` vs outside.
    let inArc : ℕ → Bool := fun w ↦ decide (min x y < w ∧ w < max x y)
    have h_exists_cross : ∃ (k : ℕ) (hk : k + 1 < (y :: rest).length),
        inArc ((y :: rest)[k]'(by omega)) ≠ inArc ((y :: rest)[k + 1]'hk) ∧
        (y :: rest)[k]'(by omega) ≠ y := by
      have hrest_ex : ∃ u ∈ rest, inArc u = true := by
        rcases List.mem_cons.mp hz₁_t with rfl | h
        · omega
        · exact ⟨z₁, h, by simp only [inArc, decide_eq_true_eq]; exact hz₁_in⟩
      have hrest_ex2 : ∃ v ∈ rest, inArc v = false := by
        rcases List.mem_cons.mp hz₂_t with rfl | h
        · omega
        · refine ⟨z₂, h, by simp only [inArc, decide_eq_false_iff_not]; omega⟩
      obtain ⟨u, hu, hu_t⟩ := hrest_ex
      obtain ⟨v, hv, hv_f⟩ := hrest_ex2
      obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hv
      have hfind : ∀ (a b : ℕ) (ha : a < rest.length) (hb : b < rest.length),
          a < b → inArc (rest[a]'ha) ≠ inArc (rest[b]'hb) →
          ∃ (t : ℕ) (ht : t + 1 < rest.length),
            inArc (rest[t]'(by omega)) ≠ inArc (rest[t + 1]'ht) := by
        intro a b ha hb hab hne
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
        induction d generalizing a with
        | zero => exact ⟨a, hb, hne⟩
        | succ d ih =>
            by_cases hstep : inArc (rest[a]'ha) ≠ inArc (rest[a + 1]'(by omega))
            · exact ⟨a, by omega, hstep⟩
            · push Not at hstep
              exact ih (a + 1) (by omega) (by omega) (by omega)
                (by rw [← hstep]; convert hne using 2; congr 1; omega)
      obtain ⟨t, ht, hne⟩ : ∃ (t : ℕ) (ht : t + 1 < rest.length),
          inArc (rest[t]'(by omega)) ≠ inArc (rest[t + 1]'ht) := by
        rcases lt_trichotomy iu iv with h | h | h
        · exact hfind iu iv hiu hiv h (by rw [hu_t, hv_f]; decide)
        · subst h; rw [hu_t] at hv_f; simp at hv_f
        · exact hfind iv iu hiv hiu h (by rw [hu_t, hv_f]; decide)
      refine ⟨t + 1, by simp [ht], hne, ?_⟩
      intro heq
      have hnd_r := (List.nodup_cons.mp htail_nd).1
      exact hnd_r (heq ▸ List.getElem_mem (by omega : t < rest.length))
    obtain ⟨k, hk, hdiff, hk_ne_y⟩ := h_exists_cross
    have hk_ne_x : (y :: rest)[k]'(by omega) ≠ x := fun h ↦ hx_not_tail (h ▸ List.getElem_mem _)
    have hk1_ne_x : (y :: rest)[k + 1]'hk ≠ x := fun h ↦ hx_not_tail (h ▸ List.getElem_mem _)
    have hk1_ne_y : (y :: rest)[k + 1]'hk ≠ y := fun h ↦
      (List.nodup_cons.mp htail_nd).1 (by
        simp only [List.getElem_cons_succ] at h
        exact h ▸ List.getElem_mem (by simp at hk; omega))
    have hnc := hseg 0 (k + 1) (by simp) (by simp at hk ⊢; omega) (by omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnc
    let u := (y :: rest)[k]'(by omega)
    let v := (y :: rest)[k + 1]'hk
    have hcross : ∀ {p q : ℕ}, (min x y < p ∧ p < max x y) →
        (q < min x y ∨ max x y < q) →
        ¬ SegmentsNoncrossing (parabolaPt x) (parabolaPt y) (parabolaPt p) (parabolaPt q) := by
      intro p q hp hq hnc'
      rcases le_total x y with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hp hq
        rcases hq with hql | hqr
        · exact not_segmentsNoncrossing_parabolaPt_of_interleave hql hp.1 hp.2 hnc'.symm.swap_left
        · exact not_segmentsNoncrossing_parabolaPt_of_interleave hp.1 hp.2 hqr hnc'
      · rw [min_eq_right hle, max_eq_left hle] at hp hq
        rcases hq with hql | hqr
        · exact not_segmentsNoncrossing_parabolaPt_of_interleave hql hp.1 hp.2
            hnc'.symm.swap_left.swap_right
        · exact not_segmentsNoncrossing_parabolaPt_of_interleave hp.1 hp.2 hqr hnc'.swap_left
    cases hu_b : inArc u <;> cases hv_b : inArc v
    · exact hdiff (hu_b.trans hv_b.symm)
    · have hu_out : u < min x y ∨ max x y < u := by
        simp only [inArc, decide_eq_false_iff_not] at hu_b; omega
      have hv_in : min x y < v ∧ v < max x y := by
        simp only [inArc, decide_eq_true_eq] at hv_b; exact hv_b
      exact hcross hv_in hu_out hnc.swap_right
    · have hu_in : min x y < u ∧ u < max x y := by
        simp only [inArc, decide_eq_true_eq] at hu_b; exact hu_b
      have hv_out : v < min x y ∨ max x y < v := by
        simp only [inArc, decide_eq_false_iff_not] at hv_b; omega
      exact hcross hu_in hv_out hnc
    · exact hdiff (hu_b.trans hv_b.symm)
  · rintro ⟨hnext, ⟨htail_nd, htail_tf, htail_seg⟩⟩
    have hy_er : y ∈ s.erase x := htail_tf ▸ List.mem_toFinset.mpr (by simp)
    have hxy : x ≠ y := (Finset.mem_erase.mp hy_er).1.symm
    have hy_s : y ∈ s := (Finset.mem_erase.mp hy_er).2
    have hx_not_t : x ∉ y :: rest := fun hm ↦
      (Finset.mem_erase.mp (htail_tf ▸ List.mem_toFinset.mpr hm)).1 rfl
    have hadj := (eq_nextCyclic_or_prevCyclic_iff hs2 hx hy_s hxy).mp hnext
    refine ⟨List.nodup_cons.mpr ⟨hx_not_t, htail_nd⟩, ?_, ?_⟩
    · ext z; rw [List.toFinset_cons, Finset.mem_insert, htail_tf, Finset.mem_erase]
      exact ⟨by rintro (rfl | ⟨_, h⟩) <;> assumption,
        fun hz ↦ by
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨hzx, hz⟩⟩
    · have hlen_cons : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact False.elim (hij rfl)
          | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hj' : j' + 1 < (y :: rest).length := by omega
              have hc_er : (y :: rest)[j']'(by omega) ∈ s.erase x :=
                htail_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)
              have hd_er : (y :: rest)[j' + 1]'hj' ∈ s.erase x :=
                htail_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)
              have hcd : (y :: rest)[j']'(by omega) ≠ (y :: rest)[j' + 1]'hj' := fun h ↦ by
                have := (List.Nodup.getElem_inj_iff htail_nd).mp h; omega
              refine segmentsNoncrossing_parabolaPt_of_cyclic_adj hxy hcd
                (Finset.mem_of_mem_erase hc_er) (Finset.mem_of_mem_erase hd_er) ?_ hadj
              rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact (Finset.mem_erase.mp hc_er).1 h1.symm
              · exact (Finset.mem_erase.mp hd_er).1 h1.symm
      | succ i' =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hi' : i' + 1 < (y :: rest).length := by omega
              have hc_er : (y :: rest)[i']'(by omega) ∈ s.erase x :=
                htail_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)
              have hd_er : (y :: rest)[i' + 1]'hi' ∈ s.erase x :=
                htail_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)
              have hcd : (y :: rest)[i']'(by omega) ≠ (y :: rest)[i' + 1]'hi' := fun h ↦ by
                have := (List.Nodup.getElem_inj_iff htail_nd).mp h; omega
              refine (segmentsNoncrossing_parabolaPt_of_cyclic_adj hxy hcd
                (Finset.mem_of_mem_erase hc_er) (Finset.mem_of_mem_erase hd_er) ?_ hadj).symm
              rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact (Finset.mem_erase.mp hc_er).1 h1.symm
              · exact (Finset.mem_erase.mp hd_er).1 h1.symm
          | succ j' =>
              exact htail_seg i' j' (by omega) (by omega) (by omega)

/-- Recursive enumeration of all directed non-crossing Hamiltonian paths of `s.image parabolaPt`
starting at `x ∈ s`. -/
def enumParabolaHamPaths (s : Finset ℕ) (x : ℕ) : Finset (List ℕ) :=
  if s.card ≤ 1 then
    if x ∈ s then {[x]} else ∅
  else if _hx : x ∈ s then
    let nxt := nextCyclic s x
    let prv := prevCyclic s x
    ((enumParabolaHamPaths (s.erase x) nxt).image (x :: ·)) ∪
      ((enumParabolaHamPaths (s.erase x) prv).image (x :: ·))
  else ∅
termination_by s.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem ‹x ∈ s›
  · exact Finset.card_erase_lt_of_mem ‹x ∈ s›

/-- Membership in `enumParabolaHamPaths s x` characterizes directed non-crossing Hamiltonian paths
starting at `x`. -/
theorem mem_enumParabolaHamPaths_iff (s : Finset ℕ) (x : ℕ) (l : List ℕ) :
    l ∈ enumParabolaHamPaths s x ↔ isParabolaHamPath s l ∧ l.head? = some x := by
  induction hn : s.card using Nat.strong_induction_on generalizing s x l with
  | ind n ih =>
      rw [enumParabolaHamPaths]
      by_cases hs1 : s.card ≤ 1
      · simp only [hs1, ↓reduceIte]
        by_cases hx : x ∈ s
        · simp only [hx, ↓reduceIte, Finset.mem_singleton]
          have hs_eq : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hx, fun y hy ↦ by
              by_contra hne
              have := Finset.one_lt_card.mpr ⟨x, hx, y, hy, Ne.symm hne⟩; omega⟩
          constructor
          · rintro rfl
            exact ⟨⟨List.nodup_singleton x, by simp [hs_eq], fun i j hi _ _ ↦ by simp at hi⟩, rfl⟩
          · rintro ⟨⟨hnd, htf, _⟩, hhd⟩
            have hlen : l.length = 1 := by rw [← List.toFinset_card_of_nodup hnd, htf, hs_eq]; simp
            obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
            simp only [List.head?_cons, Option.some.injEq] at hhd; rw [hhd]
        · simp only [hx, ↓reduceIte, Finset.notMem_empty, false_iff]
          rintro ⟨⟨_, htf, _⟩, hhd⟩
          cases l with
          | nil => simp at hhd
          | cons a tl =>
              simp only [List.head?_cons, Option.some.injEq] at hhd
              subst hhd; exact hx (htf ▸ List.mem_toFinset.mpr (by simp))
      · push Not at hs1
        simp only [show ¬ s.card ≤ 1 by omega, ↓reduceIte]
        by_cases hx : x ∈ s
        · simp only [hx, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
          have hcard_er : (s.erase x).card < n := by
            rw [← hn]; exact Finset.card_erase_lt_of_mem hx
          constructor
          · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩)
            · rw [ih _ hcard_er (s.erase x) (nextCyclic s x) tl rfl] at htl
              cases tl with
              | nil => simp at htl
              | cons y rest =>
                  simp only [List.head?_cons, Option.some.injEq] at htl
                  rcases htl with ⟨htl1, rfl⟩
                  exact ⟨(isParabolaHamPath_cons_cons_iff (by omega) hx).mpr ⟨Or.inl rfl, htl1⟩,
                    rfl⟩
            · rw [ih _ hcard_er (s.erase x) (prevCyclic s x) tl rfl] at htl
              cases tl with
              | nil => simp at htl
              | cons y rest =>
                  simp only [List.head?_cons, Option.some.injEq] at htl
                  rcases htl with ⟨htl1, rfl⟩
                  exact ⟨(isParabolaHamPath_cons_cons_iff (by omega) hx).mpr ⟨Or.inr rfl, htl1⟩,
                    rfl⟩
          · rintro ⟨hham, hhd⟩
            cases l with
            | nil => simp at hhd
            | cons a tl =>
                simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
                cases tl with
                | nil =>
                    have hlen : s.card = 1 := by
                      have := List.toFinset_card_of_nodup hham.1; rw [hham.2.1] at this
                      simpa using this
                    omega
                | cons y rest =>
                    obtain ⟨hstep, htail⟩ := (isParabolaHamPath_cons_cons_iff (by omega) hx).mp hham
                    rcases hstep with hyn | hyp
                    · left; refine ⟨y :: rest, ?_, rfl⟩
                      rw [ih _ hcard_er (s.erase a) (nextCyclic s a) (y :: rest) rfl]
                      exact ⟨htail, by simp [hyn]⟩
                    · right; refine ⟨y :: rest, ?_, rfl⟩
                      rw [ih _ hcard_er (s.erase a) (prevCyclic s a) (y :: rest) rfl]
                      exact ⟨htail, by simp [hyp]⟩
        · simp only [hx, ↓reduceDIte, Finset.notMem_empty, false_iff]
          rintro ⟨⟨_, htf, _⟩, hhd⟩
          cases l with
          | nil => simp at hhd
          | cons a tl =>
              simp only [List.head?_cons, Option.some.injEq] at hhd
              subst hhd; exact hx (htf ▸ List.mem_toFinset.mpr (by simp))

/-- Exact cardinality of `enumParabolaHamPaths s x`: `2 ^ (s.card - 2)` for `2 ≤ s.card` (`1` for
`s.card = 1`). -/
theorem card_enumParabolaHamPaths {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (enumParabolaHamPaths s x).card = 2 ^ (s.card - 2) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s x with
  | ind n ih =>
      rw [enumParabolaHamPaths, ← hn]
      by_cases hs1 : s.card ≤ 1
      · have hs_eq : s.card = 1 := by have := Finset.card_pos.mpr ⟨x, hx⟩; omega
        simp [hx, hs_eq]
      · push Not at hs1
        simp only [show ¬ s.card ≤ 1 by omega, hx, ↓reduceIte, ↓reduceDIte]
        have hcard_er : (s.erase x).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hx
        have hcard_er_eq : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hx
        have hnxt := nextCyclic_mem_erase (by omega) hx
        have hprv := prevCyclic_mem_erase (by omega) hx
        by_cases hs2 : s.card = 2
        · have hne_eq : nextCyclic s x = prevCyclic s x := by
            have hcard1 : (s.erase x).card = 1 := by omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
            rw [hy, Finset.mem_singleton] at hnxt hprv; exact hnxt.trans hprv.symm
          rw [hne_eq, Finset.union_idempotent,
            Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
            ih _ hcard_er hprv rfl, hcard_er_eq, hs2]
        · have hs3 : 3 ≤ s.card := by omega
          have hdisj : Disjoint ((enumParabolaHamPaths (s.erase x) (nextCyclic s x)).image (x :: ·))
              ((enumParabolaHamPaths (s.erase x) (prevCyclic s x)).image (x :: ·)) := by
            rw [Finset.disjoint_left]
            intro l h1 h2
            obtain ⟨tl₁, htl₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨tl₂, htl₂, heq⟩ := Finset.mem_image.mp h2
            have ht := (List.cons.inj heq).2; subst ht
            have hhd1 := (mem_enumParabolaHamPaths_iff _ _ _).mp htl₁ |>.2
            have hhd2 := (mem_enumParabolaHamPaths_iff _ _ _).mp htl₂ |>.2
            exact nextCyclic_ne_prevCyclic hs3 hx (Option.some.inj (hhd1.symm.trans hhd2))
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
            Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
            ih _ hcard_er hnxt rfl, ih _ hcard_er hprv rfl, hcard_er_eq]
          have hsub : s.card - 2 = (s.card - 1 - 2) + 1 := by omega
          rw [hsub, pow_succ]; ring

/-- Exact count of undirected non-crossing Hamiltonian paths of `s.image parabolaPt`:
`1` when `s.card ∈ {1, 2}`, and `s.card * 2 ^ (s.card - 3)` when `3 ≤ s.card`. -/
theorem numNoncrossingHamPaths_parabolaImage {s : Finset ℕ} (hs : s.Nonempty) :
    numNoncrossingHamPaths (s.image parabolaPt) =
      if s.card ≤ 2 then 1 else s.card * 2 ^ (s.card - 3) := by
  classical
  let D : Finset (List ℕ) := s.biUnion (fun x ↦ enumParabolaHamPaths s x)
  have hD_mem : ∀ l, l ∈ D ↔ isParabolaHamPath s l := fun l ↦ by
    simp only [D, Finset.mem_biUnion, mem_enumParabolaHamPaths_iff]
    constructor
    · rintro ⟨_, _, h, _⟩; exact h
    · intro h
      have hne : l ≠ [] := by
        intro hnil; subst hnil
        have := h.2.1; simp at this; exact hs.ne_empty this.symm
      obtain ⟨x, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨x, h.2.1 ▸ List.mem_toFinset.mpr (by simp), h, rfl⟩
  have hD_card : D.card = s.card * 2 ^ (s.card - 2) := by
    rw [Finset.card_biUnion]
    · calc ∑ x ∈ s, (enumParabolaHamPaths s x).card
          = ∑ _x ∈ s, 2 ^ (s.card - 2) := Finset.sum_congr rfl fun x hx ↦
              card_enumParabolaHamPaths hx
        _ = s.card * 2 ^ (s.card - 2) := by rw [Finset.sum_const, smul_eq_mul]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro l h1 h2
      have hh1 := (mem_enumParabolaHamPaths_iff s x l).mp h1 |>.2
      have hh2 := (mem_enumParabolaHamPaths_iff s y l).mp h2 |>.2
      exact hxy (Option.some.inj (hh1.symm.trans hh2))
  let φ : {l // l ∈ D} → NoncrossingHamPath (s.image parabolaPt) := fun ⟨l, hl⟩ ↦
    let hh := isHamiltonianPathSeq_iff.mp
      ((isHamiltonianPathSeq_map_parabolaPt_iff hs l).mpr ((hD_mem l).mp hl))
    ⟨NoncrossingPath.mk (l.map parabolaPt) hh.1 hh.2.1,
      (NoncrossingPath.length_mk _ _ _).trans hh.2.2⟩
  have hφ_surj : Function.Surjective φ := by
    intro P
    obtain ⟨L, hL_ne, hL_nc, hP_eq⟩ := P.1.exists_rep
    have hL_len : L.length = (s.image parabolaPt).card := by
      have := P.2; rwa [hP_eq, NoncrossingPath.length_mk] at this
    have hL_ham : IsHamiltonianPathSeq (s.image parabolaPt) L :=
      isHamiltonianPathSeq_iff.mpr ⟨hL_ne, hL_nc, hL_len⟩
    have hL_sub : ∀ p ∈ L, p ∈ s.image parabolaPt := (isNoncrossingPathSeq_iff.mp hL_nc).2.1
    have hex_pre : ∃ l : List ℕ, L = l.map parabolaPt := by
      clear hP_eq hL_len hL_ham hL_ne hL_nc
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons p tl ih =>
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hL_sub p (by simp))
          obtain ⟨l', hl'⟩ := ih (fun q hq ↦ hL_sub q (by simp [hq]))
          exact ⟨x :: l', by simp [hl']⟩
    obtain ⟨l, rfl⟩ := hex_pre
    have hlD : l ∈ D := (hD_mem l).mpr ((isHamiltonianPathSeq_map_parabolaPt_iff hs l).mp hL_ham)
    refine ⟨⟨l, hlD⟩, Subtype.ext ?_⟩
    rw [hP_eq]
  let := Fintype.ofFinite (NoncrossingHamPath (s.image parabolaPt))
  have hsum_fibers : D.card = ∑ P : NoncrossingHamPath (s.image parabolaPt),
      (Finset.univ.filter (fun x : {l // l ∈ D} ↦ φ x = P)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := (Finset.univ : Finset {l // l ∈ D}))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa using h1
  by_cases hs1 : s.card = 1
  · have hD1 : D.card = 1 := by rw [hD_card, hs1]; simp
    have hpos : 1 ≤ numNoncrossingHamPaths (s.image parabolaPt) :=
      one_le_numNoncrossingHamPaths_of_nonempty (hs.image _)
    have hle : numNoncrossingHamPaths (s.image parabolaPt) ≤ 1 := by
      rw [numNoncrossingHamPaths_eq, Nat.card_eq_fintype_card]
      have hcard := Fintype.card_le_of_surjective φ hφ_surj
      rwa [Fintype.card_coe, hD1] at hcard
    simp [show s.card ≤ 2 by omega]; omega
  · have hs2 : 2 ≤ s.card := by have := Finset.card_pos.mpr hs; omega
    have hfiber2 : ∀ P : NoncrossingHamPath (s.image parabolaPt),
        (Finset.univ.filter (fun x : {l // l ∈ D} ↦ φ x = P)).card = 2 := by
      intro P
      obtain ⟨⟨l, hlD⟩, rfl⟩ := hφ_surj P
      have hl_ham := (hD_mem l).mp hlD
      have hrev_ham : isParabolaHamPath s l.reverse := by
        rw [← isHamiltonianPathSeq_map_parabolaPt_iff hs, List.map_reverse]
        have h1 := (isHamiltonianPathSeq_map_parabolaPt_iff hs l).mpr hl_ham
        rcases isHamiltonianPathSeq_iff.mp h1 with ⟨hne, hnc, hlen⟩
        exact isHamiltonianPathSeq_iff.mpr ⟨by simp [hne], hnc.reverse, by simp [hlen]⟩
      have hl_revD : l.reverse ∈ D := (hD_mem l.reverse).mpr hrev_ham
      have hl_ne_rev : l ≠ l.reverse := by
        intro hrev
        have hlen : l.length = s.card := by rw [← hl_ham.2.1, List.toFinset_card_of_nodup hl_ham.1]
        have h0 := congrArg (fun u ↦ u[0]?) hrev
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
          List.getElem_reverse, Option.some.injEq] at h0
        have := (List.Nodup.getElem_inj_iff hl_ham.1).mp h0; omega
      have hfilt_eq : Finset.univ.filter (fun x : {l // l ∈ D} ↦ φ x = φ ⟨l, hlD⟩) =
          {⟨l, hlD⟩, ⟨l.reverse, hl_revD⟩} := by
        ext ⟨m, hmD⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.mk.injEq, φ]
        rw [NoncrossingPath.mk_eq_mk_iff, ← List.map_reverse]
        constructor
        · rintro (h | h)
          · exact Or.inl (List.map_injective_iff.mpr parabolaPt_injective h)
          · exact Or.inr (List.map_injective_iff.mpr parabolaPt_injective h)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [hfilt_eq, Finset.card_pair (fun h ↦ hl_ne_rev (congrArg Subtype.val h))]
    have h2mul : D.card = 2 * numNoncrossingHamPaths (s.image parabolaPt) := by
      rw [hsum_fibers]
      calc ∑ P : NoncrossingHamPath (s.image parabolaPt),
              (Finset.univ.filter (fun x : {l // l ∈ D} ↦ φ x = P)).card
          = ∑ _P : NoncrossingHamPath (s.image parabolaPt), 2 :=
            Finset.sum_congr rfl fun P _ ↦ hfiber2 P
        _ = 2 * numNoncrossingHamPaths (s.image parabolaPt) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
              ← numNoncrossingHamPaths_eq, mul_comm]
    by_cases hle2 : s.card ≤ 2
    · have hs_eq2 : s.card = 2 := by omega
      simp only [hle2, ↓reduceIte]
      rw [hD_card, hs_eq2] at h2mul; omega
    · simp only [hle2, ↓reduceIte]
      rw [hD_card] at h2mul
      have hpow : s.card * 2 ^ (s.card - 2) = 2 * (s.card * 2 ^ (s.card - 3)) := by
        have hsub : s.card - 2 = (s.card - 3) + 1 := by omega
        rw [hsub, pow_succ]; ring
      omega

/-- Exact count of non-crossing Hamiltonian paths of `parabolaSet n` (`3 ≤ n`):
`#ham(parabolaSet n) = n * 2 ^ (n - 3)`. -/
theorem numNoncrossingHamPaths_parabolaSet {n : ℕ} (hn : 3 ≤ n) :
    numNoncrossingHamPaths (parabolaSet n) = n * 2 ^ (n - 3) := by
  unfold parabolaSet
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [numNoncrossingHamPaths_parabolaImage hne, Finset.card_range]
  simp only [show ¬ n ≤ 2 by omega, ↓reduceIte]

/-- Exact count of non-crossing paths of `parabolaSet n` (`1 ≤ n`):
`4 * #path(parabolaSet n) = n * (3 ^ (n - 1) + 3)` (Section 5, L595). -/
theorem four_mul_numNoncrossingPaths_parabolaSet {n : ℕ} (hn : 1 ≤ n) :
    4 * numNoncrossingPaths (parabolaSet n) = n * (3 ^ (n - 1) + 3) := by
  classical
  -- Partition `NoncrossingPath (parabolaSet n)` by its nonempty vertex subset `T ⊆ range n`!
  let subOf (P : NoncrossingPath (parabolaSet n)) : Finset ℕ :=
    P.lift (fun l _ _ ↦ (Finset.range n).filter (fun k ↦ parabolaPt k ∈ l)) (by
      intro l₁ _ _ l₂ _ _ hrel
      ext k; simp only [Finset.mem_filter]
      rcases hrel with rfl | rfl
      · rfl
      · simp [List.mem_reverse])
  let NonEmptySub := (Finset.range n).powerset.filter Finset.Nonempty
  let := Fintype.ofFinite (NoncrossingPath (parabolaSet n))
  have hsub_mem : ∀ P : NoncrossingPath (parabolaSet n), subOf P ∈ NonEmptySub := by
    intro P
    obtain ⟨l, hne, hl, rfl⟩ := P.exists_rep
    simp only [subOf, NoncrossingPath.lift_mk, NonEmptySub, Finset.mem_filter,
      Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    obtain ⟨p, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ((isNoncrossingPathSeq_iff.mp hl).2.1 p (by simp))
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, by simp⟩⟩
  have hfiber_card : ∀ T ∈ NonEmptySub,
      (Finset.univ.filter (fun P : NoncrossingPath (parabolaSet n) ↦ subOf P = T)).card =
        numNoncrossingHamPaths (T.image parabolaPt) := by
    intro T hT
    obtain ⟨hT_sub, hT_ne⟩ := Finset.mem_filter.mp hT
    have hT_sub' : T ⊆ Finset.range n := Finset.mem_powerset.mp hT_sub
    let F := Finset.univ.filter (fun P : NoncrossingPath (parabolaSet n) ↦ subOf P = T)
    let toP : NoncrossingHamPath (T.image parabolaPt) → NoncrossingPath (parabolaSet n) :=
      fun Q ↦ Q.1.lift (fun l hne hl ↦ NoncrossingPath.mk l hne (by
        rcases isNoncrossingPathSeq_iff.mp hl with ⟨hnd, hmem, _, hseg⟩
        refine isNoncrossingPathSeq_iff.mpr ⟨hnd, fun p hp ↦ ?_, fun i hi ↦ ?_, hseg⟩
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hmem p hp)
          exact Finset.mem_image_of_mem _ (hT_sub' hk)
        · rw [Set.disjoint_left]; intro z hz hzS
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
            (hmem _ (List.getElem_mem (by omega : i < l.length)))
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hmem _ (List.getElem_mem hi))
          have hab : a ≠ b := fun h ↦ by
            have heq : l[i]'(by omega) = l[i + 1]'hi := ha.symm.trans (by rw [h]; exact hb)
            have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          rw [← ha, ← hb] at hz
          exact parabolaPt_notMem_openSegment hab hz)) (by
        intro l₁ hne₁ hl₁ l₂ hne₂ hl₂ hrel
        exact (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mpr hrel)
    have htoP_mem : ∀ Q : NoncrossingHamPath (T.image parabolaPt), toP Q ∈ F := by
      intro Q
      obtain ⟨l, hne, hl, hQ_eq⟩ := Q.1.exists_rep
      have hlen : l.length = (T.image parabolaPt).card := by
        have := Q.2; rwa [hQ_eq, NoncrossingPath.length_mk] at this
      have htf : l.toFinset = T.image parabolaPt := Finset.eq_of_subset_of_card_le
        (fun p hp ↦ (isNoncrossingPathSeq_iff.mp hl).2.1 p (List.mem_toFinset.mp hp))
        (by rw [List.toFinset_card_of_nodup (isNoncrossingPathSeq_iff.mp hl).1, hlen])
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, toP, hQ_eq,
        NoncrossingPath.lift_mk, subOf]
      ext k; simp only [Finset.mem_filter]
      rw [← List.mem_toFinset, htf, Finset.mem_image]
      exact ⟨fun ⟨_, j, hj, heq⟩ ↦ parabolaPt_injective heq ▸ hj,
        fun hk ↦ ⟨hT_sub' hk, k, hk, rfl⟩⟩
    have htoP_inj : Function.Injective toP := by
      intro Q₁ Q₂ hEq
      obtain ⟨l₁, hne₁, hl₁, hQ₁⟩ := Q₁.1.exists_rep
      obtain ⟨l₂, hne₂, hl₂, hQ₂⟩ := Q₂.1.exists_rep
      simp only [toP, hQ₁, hQ₂, NoncrossingPath.lift_mk] at hEq
      have hrel := (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mp hEq
      apply Subtype.ext; rw [hQ₁, hQ₂]
      exact (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mpr hrel
    have htoP_surj : ∀ P ∈ F, ∃ Q : NoncrossingHamPath (T.image parabolaPt), toP Q = P := by
      intro P hPF
      have hsubP : subOf P = T := (Finset.mem_filter.mp hPF).2
      obtain ⟨l, hne, hl, rfl⟩ := P.exists_rep
      simp only [subOf, NoncrossingPath.lift_mk] at hsubP
      rcases isNoncrossingPathSeq_iff.mp hl with ⟨hnd, hmem, hopen, hseg⟩
      have hl_memT : ∀ p ∈ l, p ∈ T.image parabolaPt := fun p hp ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hmem p hp)
        exact Finset.mem_image_of_mem _ (hsubP ▸ Finset.mem_filter.mpr ⟨hk, hp⟩)
      have hT_sub_l : T.image parabolaPt ⊆ l.toFinset := fun p hp ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
        have hk' := Finset.mem_filter.mp (hsubP.symm ▸ hk)
        exact List.mem_toFinset.mpr hk'.2
      have hlen : l.length = (T.image parabolaPt).card := by
        have htf : l.toFinset = T.image parabolaPt := Finset.Subset.antisymm
          (fun p hp ↦ hl_memT p (List.mem_toFinset.mp hp)) hT_sub_l
        rw [← htf, List.toFinset_card_of_nodup hnd]
      have hl_ncT : IsNoncrossingPathSeq (T.image parabolaPt) l :=
        isNoncrossingPathSeq_iff.mpr ⟨hnd, hl_memT,
          fun i hi ↦ (hopen i hi).mono_right
            (Finset.coe_subset.mpr (Finset.image_subset_image hT_sub')),
          hseg⟩
      refine ⟨⟨NoncrossingPath.mk l hne hl_ncT, (NoncrossingPath.length_mk _ _ _).trans hlen⟩, ?_⟩
      dsimp only [toP]; rw [NoncrossingPath.lift_mk]
    let := Fintype.ofFinite (NoncrossingHamPath (T.image parabolaPt))
    have hbij : F.card = Fintype.card (NoncrossingHamPath (T.image parabolaPt)) := by
      symm
      exact Finset.card_bij (fun Q _ ↦ toP Q) (fun Q _ ↦ htoP_mem Q)
        (fun Q₁ _ Q₂ _ h ↦ htoP_inj h) (fun P hP ↦ by
          obtain ⟨Q, rfl⟩ := htoP_surj P hP; exact ⟨Q, Finset.mem_univ Q, rfl⟩)
    rw [hbij, ← Nat.card_eq_fintype_card, ← numNoncrossingHamPaths_eq]
  have htotal : numNoncrossingPaths (parabolaSet n) =
      ∑ T ∈ NonEmptySub, numNoncrossingHamPaths (T.image parabolaPt) := by
    rw [numNoncrossingPaths_eq, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := subOf) (t := NonEmptySub)
        (fun P _ ↦ hsub_mem P)]
    exact Finset.sum_congr rfl fun T hT ↦ hfiber_card T hT
  have hby_size : numNoncrossingPaths (parabolaSet n) =
      ∑ k ∈ Finset.Icc 1 n, Nat.choose n k * (if k ≤ 2 then 1 else k * 2 ^ (k - 3)) := by
    rw [htotal]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := NonEmptySub) (t := Finset.Icc 1 n)
      (g := Finset.card) (f := fun T ↦ numNoncrossingHamPaths (T.image parabolaPt)) (by
        intro T hT
        obtain ⟨hsub, hne⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne,
          (Finset.card_le_card (Finset.mem_powerset.mp hsub)).trans_eq (Finset.card_range n)⟩)
    rw [← hpart]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hfilt_eq : NonEmptySub.filter (fun T ↦ T.card = k) =
        Finset.powersetCard k (Finset.range n) := by
      ext T; simp only [NonEmptySub, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Finset.card_pos.mp (by omega)⟩, h2⟩⟩
    rw [hfilt_eq]
    calc ∑ T ∈ Finset.powersetCard k (Finset.range n), numNoncrossingHamPaths (T.image parabolaPt)
        = ∑ _T ∈ Finset.powersetCard k (Finset.range n),
            (if k ≤ 2 then 1 else k * 2 ^ (k - 3)) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            obtain ⟨_, hTk⟩ := Finset.mem_powersetCard.mp hT
            rw [numNoncrossingHamPaths_parabolaImage (Finset.card_pos.mp (by omega)), hTk]
      _ = Nat.choose n k * (if k ≤ 2 then 1 else k * 2 ^ (k - 3)) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_range]
  -- Evaluate `4 * ∑_{k=1}^n (n.choose k) * ham(k) = n * (3^(n-1) + 3)`!
  rw [hby_size, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      4 * (Nat.choose n k * (if k ≤ 2 then 1 else k * 2 ^ (k - 3))) =
        (if k = 1 then 3 * n else 0) + n * (Nat.choose (n - 1) (k - 1) * 2 ^ (k - 1)) := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hident : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1' : k - 1 + 1 = k := by omega
      rw [hn1, hk1'] at h; linarith
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; simp [Nat.choose_one_right]; ring
    · by_cases hk_eq2 : k = 2
      · subst hk_eq2
        have hch2 : 2 * Nat.choose n 2 = n * (n - 1) := by
          simpa [Nat.choose_one_right] using hident
        simp only [show (2 : ℕ) ≤ 2 by omega, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, zero_add]
        have : 2 - 1 = 1 := rfl
        rw [this, pow_one]; linarith
      · have hk3 : 3 ≤ k := by omega
        simp only [show ¬ k ≤ 2 by omega, show k ≠ 1 by omega, ↓reduceIte, zero_add]
        have hpow : 4 * 2 ^ (k - 3) = 2 ^ (k - 1) := by
          have hsub : k - 1 = (k - 3) + 2 := by omega
          rw [hsub, pow_add]; ring
        calc 4 * (Nat.choose n k * (k * 2 ^ (k - 3)))
            = (k * Nat.choose n k) * (4 * 2 ^ (k - 3)) := by ring
          _ = (n * Nat.choose (n - 1) (k - 1)) * 2 ^ (k - 1) := by rw [hident, hpow]
          _ = n * (Nat.choose (n - 1) (k - 1) * 2 ^ (k - 1)) := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ k ∈ Finset.Icc 1 n, (if k = 1 then 3 * n else 0) = 3 * n := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 n) 1 (fun _ ↦ 3 * n)]
    simp only [Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ↓reduceIte]
  have hsum2 : ∑ k ∈ Finset.Icc 1 n, n * (Nat.choose (n - 1) (k - 1) * 2 ^ (k - 1)) =
      n * 3 ^ (n - 1) := by
    rw [← Finset.mul_sum]; congr 1
    have hbij : ∑ k ∈ Finset.Icc 1 n, Nat.choose (n - 1) (k - 1) * 2 ^ (k - 1) =
        ∑ j ∈ Finset.range n, Nat.choose (n - 1) j * 2 ^ j := by
      refine Finset.sum_nbij (fun k ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · dsimp only at h
        have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb); omega
      · have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
    rw [hbij]
    have hadd := add_pow (2 : ℕ) 1 (n - 1)
    have hnr : n - 1 + 1 = n := by omega
    rw [hnr] at hadd
    calc ∑ j ∈ Finset.range n, Nat.choose (n - 1) j * 2 ^ j
        = ∑ j ∈ Finset.range n, 2 ^ j * 1 ^ (n - 1 - j) * Nat.choose (n - 1) j := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
      _ = (2 + 1) ^ (n - 1) := hadd.symm
      _ = 3 ^ (n - 1) := by norm_num
  rw [hsum1, hsum2]; ring

/-! ### 3. Theorem 5.1 and Refutation of Literal `lem:path-upper` -/

/-- **Theorem 5.1** (Section 5, L587–591): For every `ε > 0` and every `N : ℕ`, there exists a
finite planar point set `S` of cardinality `≥ N` such that
$$\#\mathrm{path}(S) \ge \#\mathrm{ham}(S)^{\log_2 3 - \varepsilon}$$
and both `#ham(S)` and `#path(S)` grow exponentially in `|S|`
(`2 ^ (|S| - 3) ≤ #ham(S)` and `3 ^ (|S| - 1) ≤ 4 * #path(S)`). -/
theorem exists_paths_ge_ham_pow_log2_3 (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      N ≤ S.card ∧
      (2 : ℝ) ^ (S.card - 3) ≤ (numNoncrossingHamPaths S : ℝ) ∧
      (3 : ℝ) ^ (S.card - 1) ≤ 4 * (numNoncrossingPaths S : ℝ) ∧
      (numNoncrossingHamPaths S : ℝ) ^ (Real.log 3 / Real.log 2 - ε) ≤
        (numNoncrossingPaths S : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  let α : ℝ := Real.log 3 / Real.log 2 - ε
  -- Choose `n ≥ max N 4` large enough via `log n ≤ δ * n + log (1 / δ)`.
  let δ : ℝ := ε * Real.log 2 / (2 * (|α| + 2))
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hlog2_pos) (by positivity)
  let B : ℝ := (|α| + 2) * (Real.log (1 / δ) + 1) + Real.log 4 +
    3 * |α| * Real.log 2 + 2 * Real.log 3
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (ε * Real.log 2 / 2))
  let n : ℕ := max (max N 4) M
  have hn4 : 4 ≤ n := le_trans (le_max_right N 4) (le_max_left _ M)
  have hnN : N ≤ n := le_trans (le_max_left N 4) (le_max_left _ M)
  have hnM : M ≤ n := le_max_right _ M
  refine ⟨parabolaSet n, by rw [card_parabolaSet]; exact hnN, ?_, ?_, ?_⟩
  · rw [card_parabolaSet, numNoncrossingHamPaths_parabolaSet (by omega)]
    have h1 : 2 ^ (n - 3) ≤ n * 2 ^ (n - 3) := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h1
  · rw [card_parabolaSet]
    have h4 := four_mul_numNoncrossingPaths_parabolaSet (by omega : 1 ≤ n)
    have h1 : 3 ^ (n - 1) ≤ n * (3 ^ (n - 1) + 3) := by
      calc 3 ^ (n - 1) ≤ n * 3 ^ (n - 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ n * (3 ^ (n - 1) + 3) := Nat.mul_le_mul_left n (Nat.le_add_right _ _)
    rw [← h4] at h1; exact_mod_cast h1
  · have hham_eq : (numNoncrossingHamPaths (parabolaSet n) : ℝ) = (n : ℝ) * (2 : ℝ) ^ (n - 3) := by
      rw [numNoncrossingHamPaths_parabolaSet (by omega)]; push_cast; rfl
    have hpath_ge : (n : ℝ) * (3 : ℝ) ^ (n - 1) / 4 ≤
        (numNoncrossingPaths (parabolaSet n) : ℝ) := by
      have h4 : (4 : ℝ) * (numNoncrossingPaths (parabolaSet n) : ℝ) =
          (n : ℝ) * ((3 : ℝ) ^ (n - 1) + 3) := by
        exact_mod_cast four_mul_numNoncrossingPaths_parabolaSet (by omega : 1 ≤ n)
      nlinarith
    have hham_pos : 0 < (numNoncrossingHamPaths (parabolaSet n) : ℝ) := by
      rw [hham_eq]; positivity
    have hpath_pos : 0 < (numNoncrossingPaths (parabolaSet n) : ℝ) :=
      lt_of_lt_of_le (by positivity) hpath_ge
    rw [← Real.exp_log hpath_pos, Real.rpow_def_of_pos hham_pos, mul_comm]
    refine Real.exp_le_exp.mpr ?_
    have hlog_ham : Real.log (numNoncrossingHamPaths (parabolaSet n) : ℝ) =
        Real.log (n : ℝ) + ((n : ℝ) - 3) * Real.log 2 := by
      rw [hham_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have hlog_path : Real.log (n : ℝ) + ((n : ℝ) - 1) * Real.log 3 - Real.log 4 ≤
        Real.log (numNoncrossingPaths (parabolaSet n) : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpath_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n)] at h1
      simpa using h1
    have hlogn_le : Real.log (n : ℝ) ≤ δ * (n : ℝ) + Real.log (1 / δ) := by
      have hsub := Real.log_le_sub_one_of_pos (mul_pos hδ_pos (by positivity : (0 : ℝ) < n))
      rw [Real.log_mul hδ_pos.ne' (by positivity)] at hsub
      have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hα_logn : α * Real.log (n : ℝ) ≤ (|α| + 2) * Real.log (n : ℝ) := by
      nlinarith [le_abs_self α]
    have hδ_mul : (|α| + 2) * (δ * (n : ℝ)) = (ε * Real.log 2 / 2) * (n : ℝ) := by
      dsimp only [δ]; field_simp [show |α| + 2 ≠ 0 by positivity]
    have hBn : B < (ε * Real.log 2 / 2) * (n : ℝ) := by
      have h1 : B / (ε * Real.log 2 / 2) < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε * Real.log 2 / 2)).mp h1
      linarith
    have hα_def : α * Real.log 2 = Real.log 3 - ε * Real.log 2 := by
      dsimp only [α]; field_simp [hlog2_pos.ne']
    have h3α : -3 * α * Real.log 2 ≤ 3 * |α| * Real.log 2 := by
      nlinarith [neg_le_abs α]
    rw [hlog_ham]
    have hstep1 : α * (Real.log (n : ℝ) + ((n : ℝ) - 3) * Real.log 2) =
        α * Real.log (n : ℝ) + (n : ℝ) * (Real.log 3 - ε * Real.log 2) - 3 * α * Real.log 2 := by
      linear_combination (n : ℝ) * hα_def
    rw [hstep1]
    have hstep2 : (|α| + 2) * Real.log (n : ℝ) ≤
        (ε * Real.log 2 / 2) * (n : ℝ) + (|α| + 2) * Real.log (1 / δ) := by
      have := mul_le_mul_of_nonneg_left hlogn_le (by positivity : (0 : ℝ) ≤ |α| + 2)
      linarith
    dsimp only [B] at hBn
    linarith [abs_nonneg α, Real.log_pos (by norm_num : (1 : ℝ) < 4)]

/-- **Formal refutation of the literal printed form of Lemma `lem:path-upper`** (`main.tex` L214,
which omits `+ 1` inside `k * (log(n / (k + 1)) + 1)`): for every constant `C : ℝ`, there exists a
finite planar point set `S` (`parabolaSet n` for sufficiently large `n`) with `2 ≤ S.card` whose
`log #path(S)` strictly exceeds `C * (log |S| + offline S * log (|S| / (offline S + 1)))`. -/
theorem path_upper_literal_counterexample :
    ∀ C : ℝ, ¬ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
      Real.log (numNoncrossingPaths S : ℝ) ≤
        C * (Real.log (S.card : ℝ) +
          (offline S : ℝ) * Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1))) := by
  intro C hC
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  let δ : ℝ := Real.log 3 / (2 * C')
  have hδ_pos : 0 < δ := div_pos hlog3_pos (by linarith)
  let B : ℝ := C' * (Real.log (1 / δ) + 1) + Real.log 4 + Real.log 3
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (Real.log 3 / 2))
  let n : ℕ := max 4 M
  have hn4 : 4 ≤ n := le_max_left 4 M
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hnM : M ≤ n := le_max_right 4 M
  have hspec := hC (parabolaSet n) (by rw [card_parabolaSet]; omega)
  rw [card_parabolaSet, offline_parabolaSet (by omega)] at hspec
  have hpath_ge : (n : ℝ) * (3 : ℝ) ^ (n - 1) / 4 ≤ (numNoncrossingPaths (parabolaSet n) : ℝ) := by
    have h4 : (4 : ℝ) * (numNoncrossingPaths (parabolaSet n) : ℝ) =
        (n : ℝ) * ((3 : ℝ) ^ (n - 1) + 3) := by
      exact_mod_cast four_mul_numNoncrossingPaths_parabolaSet (by omega : 1 ≤ n)
    nlinarith
  have hlog_lhs : ((n : ℝ) - 1) * Real.log 3 - Real.log 4 ≤
      Real.log (numNoncrossingPaths (parabolaSet n) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpath_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hk_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  rw [hk_cast] at hspec
  have hden_pos : (0 : ℝ) < (n : ℝ) - 2 + 1 := by linarith
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  have hlog_frac_le : ((n : ℝ) - 2) * Real.log ((n : ℝ) / ((n : ℝ) - 2 + 1)) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < n) hden_pos)
    have hmul := mul_le_mul_of_nonneg_left h1 hn2_nn
    have hrat : ((n : ℝ) - 2) * ((n : ℝ) / ((n : ℝ) - 2 + 1) - 1) ≤ 1 := by
      have heq : (n : ℝ) / ((n : ℝ) - 2 + 1) - 1 = 1 / ((n : ℝ) - 2 + 1) := by
        field_simp [hden_pos.ne']; ring
      rw [heq, mul_one_div, div_le_one hden_pos]; linarith
    exact hmul.trans hrat
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_frac_nn : 0 ≤ ((n : ℝ) - 2) * Real.log ((n : ℝ) / ((n : ℝ) - 2 + 1)) := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 2 + 1) := (one_le_div hden_pos).mpr (by linarith)
    exact mul_nonneg hn2_nn (Real.log_nonneg hge1)
  have hrhs_le : C * (Real.log (n : ℝ) + ((n : ℝ) - 2) *
      Real.log ((n : ℝ) / ((n : ℝ) - 2 + 1))) ≤ C' * (Real.log (n : ℝ) + 1) := by
    calc C * (Real.log (n : ℝ) + ((n : ℝ) - 2) * Real.log ((n : ℝ) / ((n : ℝ) - 2 + 1)))
        ≤ C' * (Real.log (n : ℝ) + ((n : ℝ) - 2) * Real.log ((n : ℝ) / ((n : ℝ) - 2 + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (add_nonneg hlogn_nn hlog_frac_nn)
      _ ≤ C' * (Real.log (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hC'_pos.le
  have hlogn_le : Real.log (n : ℝ) ≤ δ * (n : ℝ) + Real.log (1 / δ) := by
    have hsub := Real.log_le_sub_one_of_pos (mul_pos hδ_pos (by positivity : (0 : ℝ) < n))
    rw [Real.log_mul hδ_pos.ne' (by positivity)] at hsub
    have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    linarith
  have hC'_δ : C' * (δ * (n : ℝ)) = (Real.log 3 / 2) * (n : ℝ) := by
    dsimp only [δ]; field_simp [hC'_pos.ne']
  have hBn : B < (Real.log 3 / 2) * (n : ℝ) := by
    have h1 : B / (Real.log 3 / 2) < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.log 3 / 2)).mp h1
    linarith
  dsimp only [B] at hBn
  nlinarith [mul_le_mul_of_nonneg_left hlogn_le hC'_pos.le]

end Papers.arxiv_2303_00147
