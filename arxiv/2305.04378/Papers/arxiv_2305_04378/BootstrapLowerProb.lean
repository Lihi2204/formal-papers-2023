module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.BootstrapLowerCore

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Bootstrap Percolation Lower-Bound Inductive Step and FKG Counting

Combinatorial connected-component decomposition, black-vertex counting, and fixed-history FKG
expectation bounds for the inductive step of `\label{lemma-bp-lb-key}` in bootstrap percolation
comparison dynamics on $B_n$:

1. **Orientation and connected-component decomposition**: unified row/column coordinates,
   neighbor-count decomposition for trigger vertices, connected-component partitioning of trigger
   sets by perpendicular periodic distance $> \rho$, and the double-counting black-vertex bounds
   $2 u \ge s(r - a - b)$ and $u + s(s - 1) \ge s(r - a - b)$.
2. **Configuration exponents (`bpReqBlack`, `bpConfigExp`)**: deterministic minimum black-vertex
   thresholds and upper bounds on the total exponent of every valid configuration type by both
   $\beta(m)$ and $\beta(\ell + 1)$.
3. **Fixed-history FKG Markov bound (`bpCompDeltaClumpCountD_prob_good_le`)**: conditioning on
   good round-$\ell$ histories `IsGoodBpHistory`, bounding each trigger-component event via
   `setBernoulli_real_inter_le_mul_of_isUpperSet_of_lowerSlice`, and summing over all good
   histories and configuration types.

## Main declarations

- `Papers.arxiv_2305_04378.bpRowDiam`, `Papers.arxiv_2305_04378.bpColDiam`,
  `Papers.arxiv_2305_04378.IsGoodBpHistory`,
  `Papers.arxiv_2305_04378.bpStepConst`,
  `Papers.arxiv_2305_04378.bpCompDeltaClumpCountD_prob_good_le`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{lemma-bp-lb-key}` (lines 1275–1367): FKG conditioning on colored lines and inductive
  step for $L_m^{(\ell)}$ and $\Delta L_m^{(\ell)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset unitInterval

/-! ### 1. Orientation, connected components, and black-vertex double counting -/

section TriggerGeometry

/-- Main coordinate of a lattice vertex relative to orientation `dir` (`true` = horizontal). -/
def bpMainCoord (dir : Bool) (v : ℤ × ℤ) : ℤ := if dir then v.2 else v.1
theorem bpMainCoord_def (dir : Bool) (v : ℤ × ℤ) :
    bpMainCoord dir v = if dir then v.2 else v.1 := by rfl

/-- Perpendicular coordinate of a lattice vertex relative to orientation `dir`. -/
def bpPerpCoord (dir : Bool) (v : ℤ × ℤ) : ℤ := if dir then v.1 else v.2
theorem bpPerpCoord_def (dir : Bool) (v : ℤ × ℤ) :
    bpPerpCoord dir v = if dir then v.1 else v.2 := by rfl

/-- Reconstruct a lattice vertex from `(main, perp)` coordinates in orientation `dir`. -/
def bpMkVertex (dir : Bool) (y x : ℤ) : ℤ × ℤ := if dir then (x, y) else (y, x)

/-- Main-direction saturated line set extracted from a state pair `st`. -/
def bpMainLines (dir : Bool) (st : Finset ℤ × Finset ℤ) : Finset ℤ := if dir then st.1 else st.2
theorem bpMainLines_def (dir : Bool) (st : Finset ℤ × Finset ℤ) :
    bpMainLines dir st = if dir then st.1 else st.2 := by rfl

/-- Perpendicular-direction saturated line set extracted from a state pair `st`. -/
def bpPerpLines (dir : Bool) (st : Finset ℤ × Finset ℤ) : Finset ℤ := if dir then st.2 else st.1
theorem bpPerpLines_def (dir : Bool) (st : Finset ℤ × Finset ℤ) :
    bpPerpLines dir st = if dir then st.2 else st.1 := by rfl

theorem bpMkVertex_coords (dir : Bool) (v : ℤ × ℤ) :
    bpMkVertex dir (bpMainCoord dir v) (bpPerpCoord dir v) = v := by
  cases dir <;> cases v <;> rfl

private lemma bpMainCoord_mkVertex (dir : Bool) (y x : ℤ) :
    bpMainCoord dir (bpMkVertex dir y x) = y := by
  cases dir <;> rfl

private lemma bpPerpCoord_mkVertex (dir : Bool) (y x : ℤ) :
    bpPerpCoord dir (bpMkVertex dir y x) = x := by
  cases dir <;> rfl

private lemma bpMkVertex_mem_box {n : ℕ} (dir : Bool) {y x : ℤ} :
    bpMkVertex dir y x ∈ latticeBox2D n ↔
      (0 ≤ y ∧ y < (n : ℤ)) ∧ (0 ≤ x ∧ x < (n : ℤ)) := by
  cases dir <;> simp [bpMkVertex, mem_latticeBox2D, and_comm]

theorem bpTriggers_dir_spec (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) (dir : Bool) :
    let st := bpCompState r ρ n ξ₀ ℓ
    let st' := bpCompState r ρ n ξ₀ (ℓ + 1)
    let T := bpCompTriggers r ρ n ξ₀ ℓ
    (bpMainLines dir st' \ bpMainLines dir st = T.image (bpMainCoord dir)) ∧
    (∀ v ∈ T, v ∈ latticeBox2D n ∧ bpMainCoord dir v ∉ bpMainLines dir st ∧
      bpPerpCoord dir v ∉ bpPerpLines dir st ∧ bpCompHasEnoughNb r ρ n st.1 st.2 ξ₀ v) ∧
    (∀ v ∈ T, ∀ w ∈ T, bpMainCoord dir v = bpMainCoord dir w → v = w) ∧
    (∀ v ∈ T, ∀ w ∈ T, bpPerpCoord dir v = bpPerpCoord dir w → v = w) := by
  have h := bpCompTriggers_spec r ρ n ξ₀ ℓ
  cases dir
  · exact ⟨h.2.1, fun v hv ↦ let hv' := h.2.2.1 v hv; ⟨hv'.1, hv'.2.2.1, hv'.2.1, hv'.2.2.2⟩,
      h.2.2.2.1, h.2.2.2.2⟩
  · exact ⟨h.1, fun v hv ↦ let hv' := h.2.2.1 v hv; ⟨hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2⟩,
      h.2.2.2.2, h.2.2.2.1⟩

private lemma disjoint_crossPeriodicNhd_of_sep {ρ n : ℕ} (hn : 1 ≤ n) (dir : Bool)
    {v w : ℤ × ℤ} (hv : v ∈ latticeBox2D n) (hw : w ∈ latticeBox2D n)
    (hmain : bpMainCoord dir v ≠ bpMainCoord dir w)
    (hperp : ρ < periodicDist n (bpPerpCoord dir v) (bpPerpCoord dir w)) :
    Disjoint (crossPeriodicNhd ρ n v) (crossPeriodicNhd ρ n w) := by
  rw [Finset.disjoint_left]
  intro y hyv hyw
  rw [crossPeriodicNhd_def, Finset.mem_union] at hyv hyw
  have hperp_ne : bpPerpCoord dir v ≠ bpPerpCoord dir w := by
    intro heq; rw [heq, periodicDist_self] at hperp; omega
  cases dir
  · simp only [bpMainCoord, bpPerpCoord, Bool.false_eq_true, ↓reduceIte] at hmain hperp hperp_ne
    rcases hyv with hvh | hvv <;> rcases hyw with hwh | hwv
    · have h1 := (mem_crossPeriodicHorizNhd_iff hn hv).mp hvh
      have h2 := (mem_crossPeriodicHorizNhd_iff hn hw).mp hwh
      exact hperp_ne (h1.2.1.symm.trans h2.2.1)
    · have h1 := (mem_crossPeriodicHorizNhd_iff hn hv).mp hvh
      have h2 := (mem_crossPeriodicVertNhd_iff hn hw).mp hwv
      have hdist : periodicDist n v.2 w.2 ≤ ρ := by rw [← h1.2.1]; exact h2.2.2
      omega
    · have h1 := (mem_crossPeriodicVertNhd_iff hn hv).mp hvv
      have h2 := (mem_crossPeriodicHorizNhd_iff hn hw).mp hwh
      have hdist : periodicDist n w.2 v.2 ≤ ρ := by rw [← h2.2.1]; exact h1.2.2
      rw [periodicDist_symm] at hdist; omega
    · have h1 := (mem_crossPeriodicVertNhd_iff hn hv).mp hvv
      have h2 := (mem_crossPeriodicVertNhd_iff hn hw).mp hwv
      exact hmain (h1.2.1.symm.trans h2.2.1)
  · simp only [bpMainCoord, bpPerpCoord, ↓reduceIte] at hmain hperp hperp_ne
    rcases hyv with hvh | hvv <;> rcases hyw with hwh | hwv
    · have h1 := (mem_crossPeriodicHorizNhd_iff hn hv).mp hvh
      have h2 := (mem_crossPeriodicHorizNhd_iff hn hw).mp hwh
      exact hmain (h1.2.1.symm.trans h2.2.1)
    · have h1 := (mem_crossPeriodicHorizNhd_iff hn hv).mp hvh
      have h2 := (mem_crossPeriodicVertNhd_iff hn hw).mp hwv
      have hdist : periodicDist n w.1 v.1 ≤ ρ := by rw [← h2.2.1]; exact h1.2.2
      rw [periodicDist_symm] at hdist; omega
    · have h1 := (mem_crossPeriodicVertNhd_iff hn hv).mp hvv
      have h2 := (mem_crossPeriodicHorizNhd_iff hn hw).mp hwh
      have hdist : periodicDist n v.1 w.1 ≤ ρ := by rw [← h1.2.1]; exact h2.2.2
      omega
    · have h1 := (mem_crossPeriodicVertNhd_iff hn hv).mp hvv
      have h2 := (mem_crossPeriodicVertNhd_iff hn hw).mp hwv
      exact hperp_ne (h1.2.1.symm.trans h2.2.1)

/-- Number of blue periodic neighbors of `v` is at most the sum of blue main and perpendicular
lines within periodic distance `ρ` of `v`. -/
private lemma ncard_blue_inter_crossPeriodicNhd_le {ρ n : ℕ} (hn : 1 ≤ n) (dir : Bool)
    (st : Finset ℤ × Finset ℤ) {v : ℤ × ℤ} (hv : v ∈ latticeBox2D n)
    (hvm : bpMainCoord dir v ∉ bpMainLines dir st)
    (hvp : bpPerpCoord dir v ∉ bpPerpLines dir st) :
    ((((crossPeriodicNhd ρ n v).erase v : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
        bpCompBlueSet n st.1 st.2).ncard ≤
      #(bpMainLines dir st ∩ periodicBall n ρ (bpMainCoord dir v)) +
        #(bpPerpLines dir st ∩ periodicBall n ρ (bpPerpCoord dir v)) := by
  have hv2 : v.2 ∉ st.1 := by cases dir <;> assumption
  have hv1 : v.1 ∉ st.2 := by cases dir <;> assumption
  let S_row : Finset (ℤ × ℤ) :=
    (st.1 ∩ periodicBall n ρ v.2).image fun j ↦ (v.1, j)
  let S_col : Finset (ℤ × ℤ) :=
    (st.2 ∩ periodicBall n ρ v.1).image fun i ↦ (i, v.2)
  have hsub : ((((crossPeriodicNhd ρ n v).erase v : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
      bpCompBlueSet n st.1 st.2) ⊆ ((S_row ∪ S_col : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro y ⟨hyN, hyB⟩
    rw [Finset.mem_coe, Finset.mem_erase, crossPeriodicNhd_def, Finset.mem_union] at hyN
    rw [mem_bpCompBlueSet, mem_latticeBox2D] at hyB
    rw [Finset.mem_coe, Finset.mem_union]
    rcases hyN.2 with hyh | hyv
    · have h := (mem_crossPeriodicHorizNhd_iff hn hv).mp hyh
      have hy1_col : y.1 ∈ st.2 := hyB.2.resolve_left (fun hmem ↦ hv2 (h.2.1 ▸ hmem))
      refine Or.inr (Finset.mem_image.mpr ⟨y.1, Finset.mem_inter.mpr ⟨hy1_col,
        mem_periodicBall.mpr ⟨hyB.1.1, h.2.2⟩⟩, Prod.ext rfl h.2.1.symm⟩)
    · have h := (mem_crossPeriodicVertNhd_iff hn hv).mp hyv
      have hy2_row : y.2 ∈ st.1 := hyB.2.resolve_right (fun hmem ↦ hv1 (h.2.1 ▸ hmem))
      refine Or.inl (Finset.mem_image.mpr ⟨y.2, Finset.mem_inter.mpr ⟨hy2_row,
        mem_periodicBall.mpr ⟨hyB.1.2, h.2.2⟩⟩, Prod.ext h.2.1.symm rfl⟩)
  have hle : ((((crossPeriodicNhd ρ n v).erase v : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
      bpCompBlueSet n st.1 st.2).ncard ≤ #(S_row ∪ S_col) := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (S_row ∪ S_col).finite_toSet
  have hcard : #(S_row ∪ S_col) ≤
      #(st.1 ∩ periodicBall n ρ v.2) + #(st.2 ∩ periodicBall n ρ v.1) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hdir : #(st.1 ∩ periodicBall n ρ v.2) + #(st.2 ∩ periodicBall n ρ v.1) =
      #(bpMainLines dir st ∩ periodicBall n ρ (bpMainCoord dir v)) +
        #(bpPerpLines dir st ∩ periodicBall n ρ (bpPerpCoord dir v)) := by
    cases dir <;> simp [bpMainLines, bpPerpLines, bpMainCoord, bpPerpCoord, add_comm]
  omega

/-- If `v` triggers at step `ℓ + 2` (`ℓ + 1 ≥ 1`) and sees no new main lines within distance `ρ`,
then `v` must see a new perpendicular line within distance `ρ`. -/
theorem exists_new_perp_of_no_new_main {r ρ n ℓ : ℕ} (hn : 1 ≤ n) (dir : Bool)
    {ξ₀ : Set (ℤ × ℤ)} {v : ℤ × ℤ} (hv : v ∈ bpCompTriggers r ρ n ξ₀ (ℓ + 1))
    (hmain_old : bpMainLines dir (bpCompState r ρ n ξ₀ (ℓ + 1)) ∩
        periodicBall n ρ (bpMainCoord dir v) ⊆ bpMainLines dir (bpCompState r ρ n ξ₀ ℓ)) :
    ∃ x ∈ bpPerpLines dir (bpCompState r ρ n ξ₀ (ℓ + 1)) \
        bpPerpLines dir (bpCompState r ρ n ξ₀ ℓ),
      periodicDist n x (bpPerpCoord dir v) ≤ ρ := by
  by_contra hnone
  push Not at hnone
  have hspec := bpTriggers_dir_spec r ρ n ξ₀ (ℓ + 1) dir
  have hv_prop := hspec.2.1 v hv
  have hnot_prev := not_bpCompHasEnoughNb_prev_of_mem_triggers hv
  apply hnot_prev
  have hnb := hv_prop.2.2.2
  rw [bpCompHasEnoughNb_def] at hnb ⊢
  refine hnb.trans (Set.ncard_le_ncard ?_
    (((crossPeriodicNhd ρ n v).erase v).finite_toSet.inter_of_left _))
  intro y ⟨hyN, hyU⟩
  refine ⟨hyN, hyU.elim Or.inl fun hyB ↦ Or.inr ?_⟩
  rw [Finset.mem_coe, Finset.mem_erase, crossPeriodicNhd_def, Finset.mem_union] at hyN
  rw [mem_bpCompBlueSet] at hyB ⊢
  refine ⟨hyB.1, ?_⟩
  have hyB_box := mem_latticeBox2D.mp hyB.1
  have hv2 : v.2 ∉ (bpCompState r ρ n ξ₀ (ℓ + 1)).1 := by
    cases dir
    · exact hv_prop.2.2.1
    · exact hv_prop.2.1
  have hv1 : v.1 ∉ (bpCompState r ρ n ξ₀ (ℓ + 1)).2 := by
    cases dir
    · exact hv_prop.2.1
    · exact hv_prop.2.2.1
  rcases hyN.2 with hyh | hyv
  · have h := (mem_crossPeriodicHorizNhd_iff hn hv_prop.1).mp hyh
    have hy1_col : y.1 ∈ (bpCompState r ρ n ξ₀ (ℓ + 1)).2 :=
      hyB.2.resolve_left fun hmem ↦ hv2 (h.2.1 ▸ hmem)
    refine Or.inr ?_
    cases dir
    · exact hmain_old (Finset.mem_inter.mpr ⟨hy1_col, mem_periodicBall.mpr ⟨hyB_box.1, h.2.2⟩⟩)
    · by_contra hnot
      exact absurd h.2.2 (not_le_of_gt (hnone y.1 (Finset.mem_sdiff.mpr ⟨hy1_col, hnot⟩)))
  · have h := (mem_crossPeriodicVertNhd_iff hn hv_prop.1).mp hyv
    have hy2_row : y.2 ∈ (bpCompState r ρ n ξ₀ (ℓ + 1)).1 :=
      hyB.2.resolve_right fun hmem ↦ hv1 (h.2.1 ▸ hmem)
    refine Or.inl ?_
    cases dir
    · by_contra hnot
      exact absurd h.2.2 (not_le_of_gt (hnone y.2 (Finset.mem_sdiff.mpr ⟨hy2_row, hnot⟩)))
    · exact hmain_old (Finset.mem_inter.mpr ⟨hy2_row, mem_periodicBall.mpr ⟨hyB_box.2, h.2.2⟩⟩)

/-- Non-blue periodic cross neighborhood of a trigger component `W` relative to blue state `st`. -/
def bpCompNonBlueNhd (ρ n : ℕ) (st : Finset ℤ × Finset ℤ)
    (W : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (W.biUnion fun v ↦ (crossPeriodicNhd ρ n v).erase v).filter fun y ↦
    ¬ (y ∈ latticeBox2D n ∧ (y.2 ∈ st.1 ∨ y.1 ∈ st.2))

private lemma mem_bpCompNonBlueNhd {ρ n : ℕ} {st : Finset ℤ × Finset ℤ}
    {W : Finset (ℤ × ℤ)} {y : ℤ × ℤ} :
    y ∈ bpCompNonBlueNhd ρ n st W ↔
      (∃ v ∈ W, y ∈ (crossPeriodicNhd ρ n v).erase v) ∧ y ∉ bpCompBlueSet n st.1 st.2 := by
  simp only [bpCompNonBlueNhd, Finset.mem_filter, Finset.mem_biUnion, mem_bpCompBlueSet]

private lemma card_bpCompNonBlueNhd_le (ρ n : ℕ) (st : Finset ℤ × Finset ℤ) (W : Finset (ℤ × ℤ)) :
    #(bpCompNonBlueNhd ρ n st W) ≤ #W * (4 * ρ + 2) := by
  calc
    #(bpCompNonBlueNhd ρ n st W)
      ≤ #(W.biUnion fun v ↦ (crossPeriodicNhd ρ n v).erase v) := Finset.card_filter_le _ _
    _ ≤ ∑ v ∈ W, #((crossPeriodicNhd ρ n v).erase v) := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ W, (4 * ρ + 2) := Finset.sum_le_sum fun v _ ↦ card_crossPeriodicNhd_erase_le ρ n v
    _ = #W * (4 * ρ + 2) := by simp

/-- Deterministic minimum number of black vertices required by a component of `s` triggers
with at most `a` blue main lines and `b` blue perpendicular lines. -/
def bpReqBlack (r a b s : ℕ) : ℕ :=
  max ((s * (r - a - b) + 1) / 2) (s * (r - a - b) - s * (s - 1))

private lemma bpReqBlack_two_mul {r a b s : ℕ} :
    s * (r - a - b) ≤ 2 * bpReqBlack r a b s := by
  have h : (s * (r - a - b) + 1) / 2 ≤ bpReqBlack r a b s := le_max_left _ _
  omega

private lemma bpReqBlack_add_grid {r a b s : ℕ} :
    s * (r - a - b) ≤ bpReqBlack r a b s + s * (s - 1) := by
  have h : s * (r - a - b) - s * (s - 1) ≤ bpReqBlack r a b s := le_max_right _ _
  omega

private lemma sub_le_bpReqBlack {r a b s : ℕ} (hs : 1 ≤ s) :
    r - a - b ≤ bpReqBlack r a b s := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · have h := bpReqBlack_add_grid (r := r) (a := a) (b := b) (s := 1)
    simpa using h
  · have h := bpReqBlack_two_mul (r := r) (a := a) (b := b) (s := s)
    have h2 : 2 * (r - a - b) ≤ s * (r - a - b) := Nat.mul_le_mul_right _ hs2
    omega

/-- Double-counting black-vertex bound on a trigger component `W`: if `W` has injective row and
column coordinates and every `v ∈ W` has at most `a` blue main and `b` blue perpendicular
neighbors, then `bpCompNonBlueNhd ρ n st W ∩ ξ₀` has cardinality at least `bpReqBlack r a b #W`. -/
theorem bpReqBlack_le_card_black_inter {r ρ n a b : ℕ} (hn : 1 ≤ n) (dir : Bool)
    (st : Finset ℤ × Finset ℤ) {ξ₀ : Set (ℤ × ℤ)} {W : Finset (ℤ × ℤ)}
    (hW_box : ∀ v ∈ W, v ∈ latticeBox2D n)
    (hW_m : ∀ v ∈ W, bpMainCoord dir v ∉ bpMainLines dir st)
    (hW_p : ∀ v ∈ W, bpPerpCoord dir v ∉ bpPerpLines dir st)
    (hW_nb : ∀ v ∈ W, bpCompHasEnoughNb r ρ n st.1 st.2 ξ₀ v)
    (hinj_m : ∀ v ∈ W, ∀ w ∈ W, bpMainCoord dir v = bpMainCoord dir w → v = w)
    (hinj_p : ∀ v ∈ W, ∀ w ∈ W, bpPerpCoord dir v = bpPerpCoord dir w → v = w)
    (ha : ∀ v ∈ W, #(bpMainLines dir st ∩ periodicBall n ρ (bpMainCoord dir v)) ≤ a)
    (hb : ∀ v ∈ W, #(bpPerpLines dir st ∩ periodicBall n ρ (bpPerpCoord dir v)) ≤ b) :
    let _ := Classical.decPred fun y : ℤ × ℤ ↦ y ∈ ξ₀
    bpReqBlack r a b #W ≤ #((bpCompNonBlueNhd ρ n st W).filter fun y ↦ y ∈ ξ₀) := by
  classical
  let U : Finset (ℤ × ℤ) := (bpCompNonBlueNhd ρ n st W).filter fun y ↦ y ∈ ξ₀
  let Uv : (ℤ × ℤ) → Finset (ℤ × ℤ) := fun v ↦
    (((crossPeriodicNhd ρ n v).erase v).filter fun y ↦ y ∉ bpCompBlueSet n st.1 st.2 ∧ y ∈ ξ₀)
  have hinj1 : ∀ v ∈ W, ∀ w ∈ W, v.1 = w.1 → v = w := by
    cases dir
    · exact hinj_m
    · exact hinj_p
  have hinj2 : ∀ v ∈ W, ∀ w ∈ W, v.2 = w.2 → v = w := by
    cases dir
    · exact hinj_p
    · exact hinj_m
  have hUv_sub : ∀ v ∈ W, Uv v ⊆ U := by
    intro v hv y hy
    simp only [Uv, Finset.mem_filter] at hy
    simp only [U, Finset.mem_filter, mem_bpCompNonBlueNhd]
    exact ⟨⟨⟨v, hv, hy.1⟩, hy.2.1⟩, hy.2.2⟩
  have hUv_ge : ∀ v ∈ W, r - a - b ≤ #(Uv v) := fun v hv ↦ by
    have hnb := (bpCompHasEnoughNb_def r ρ n st.1 st.2 ξ₀ v).mp (hW_nb v hv)
    have hblue := ncard_blue_inter_crossPeriodicNhd_le (ρ := ρ) hn dir st (hW_box v hv)
      (hW_m v hv) (hW_p v hv)
    have hsub : ((((crossPeriodicNhd ρ n v).erase v : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
        ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n st.1 st.2)) ⊆
        (Uv v : Set (ℤ × ℤ)) ∪
          ((((crossPeriodicNhd ρ n v).erase v : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
            bpCompBlueSet n st.1 st.2) := by
      intro y ⟨hyN, hyU⟩
      by_cases hyB : y ∈ bpCompBlueSet n st.1 st.2
      · exact Or.inr ⟨hyN, hyB⟩
      · refine Or.inl ?_
        have hyξ : y ∈ ξ₀ := (hyU.resolve_right hyB).1
        simp only [Uv, Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_coe.mp hyN, hyB, hyξ⟩
    have hle := Set.ncard_le_ncard hsub
      ((Uv v).finite_toSet.union (((crossPeriodicNhd ρ n v).erase v).finite_toSet.inter_of_left _))
    have hunion := Set.ncard_union_le (Uv v : Set (ℤ × ℤ))
      ((((crossPeriodicNhd ρ n v).erase v : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
        bpCompBlueSet n st.1 st.2)
    rw [Set.ncard_coe_finset] at hunion
    have ha' := ha v hv
    have hb' := hb v hv
    omega
  have hsum_ge : #W * (r - a - b) ≤ ∑ v ∈ W, #(Uv v) := by
    calc
      #W * (r - a - b) = ∑ _v ∈ W, (r - a - b) := by simp
      _ ≤ ∑ v ∈ W, #(Uv v) := Finset.sum_le_sum hUv_ge
  let deg : ℤ × ℤ → ℕ := fun y ↦ #(W.filter fun v ↦ y ∈ Uv v)
  have hswap : ∑ v ∈ W, #(Uv v) = ∑ y ∈ U, deg y := by
    calc
      ∑ v ∈ W, #(Uv v) = ∑ v ∈ W, ∑ y ∈ U, if y ∈ Uv v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hUv_sub v hv)]
      _ = ∑ y ∈ U, ∑ v ∈ W, if y ∈ Uv v then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ U, deg y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.card_filter]
  have hdeg_le2 : ∀ y ∈ U, deg y ≤ 2 := fun y _ ↦ by
    have hsub : W.filter (fun v ↦ y ∈ Uv v) ⊆
        W.filter (fun v ↦ v.1 = y.1) ∪ W.filter (fun v ↦ v.2 = y.2) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hyN : y ∈ (crossPeriodicNhd ρ n v).erase v := (Finset.mem_filter.mp hv.2).1
      rw [Finset.mem_erase, crossPeriodicNhd_def, Finset.mem_union] at hyN
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hyN.2 with hyh | hyv
      · exact Or.inr ⟨hv.1, ((mem_crossPeriodicHorizNhd_iff hn (hW_box v hv.1)).mp hyh).2.1.symm⟩
      · exact Or.inl ⟨hv.1, ((mem_crossPeriodicVertNhd_iff hn (hW_box v hv.1)).mp hyv).2.1.symm⟩
    have hc1 : #(W.filter fun v ↦ v.1 = y.1) ≤ 1 := Finset.card_le_one.mpr fun v hv w hw ↦ by
      rw [Finset.mem_filter] at hv hw
      exact hinj1 v hv.1 w hw.1 (hv.2.trans hw.2.symm)
    have hc2 : #(W.filter fun v ↦ v.2 = y.2) ≤ 1 := Finset.card_le_one.mpr fun v hv w hw ↦ by
      rw [Finset.mem_filter] at hv hw
      exact hinj2 v hv.1 w hw.1 (hv.2.trans hw.2.symm)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have h2u : #W * (r - a - b) ≤ 2 * #U := by
    calc
      #W * (r - a - b) ≤ ∑ y ∈ U, deg y := hswap ▸ hsum_ge
      _ ≤ ∑ _y ∈ U, 2 := Finset.sum_le_sum hdeg_le2
      _ = 2 * #U := by simp [mul_comm]
  have hgrid : #W * (r - a - b) ≤ #U + #W * (#W - 1) := by
    let U2 : Finset (ℤ × ℤ) := U.filter fun y ↦ 2 ≤ deg y
    have hU2_sub : U2 ⊆ W.offDiag.image fun p ↦ (p.1.1, p.2.2) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hgt1 : 1 < #(W.filter fun v ↦ y ∈ Uv v) := by dsimp only [deg] at hy; omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hgt1
      rw [Finset.mem_filter] at hv₁ hv₂
      have hy_or : ∀ v ∈ W, y ∈ Uv v → (v.1 = y.1 ∧ v.2 ≠ y.2) ∨ (v.2 = y.2 ∧ v.1 ≠ y.1) := by
        intro v hv hmem
        have hyN : y ∈ (crossPeriodicNhd ρ n v).erase v := (Finset.mem_filter.mp hmem).1
        rw [Finset.mem_erase, crossPeriodicNhd_def, Finset.mem_union] at hyN
        rcases hyN.2 with hyh | hyv
        · have hy2 : v.2 = y.2 :=
            ((mem_crossPeriodicHorizNhd_iff hn (hW_box v hv)).mp hyh).2.1.symm
          exact Or.inr ⟨hy2, fun hy1 ↦ hyN.1 (Prod.ext hy1.symm hy2.symm)⟩
        · have hy1 : v.1 = y.1 :=
            ((mem_crossPeriodicVertNhd_iff hn (hW_box v hv)).mp hyv).2.1.symm
          exact Or.inl ⟨hy1, fun hy2 ↦ hyN.1 (Prod.ext hy1.symm hy2.symm)⟩
      rw [Finset.mem_image]
      rcases hy_or v₁ hv₁.1 hv₁.2 with ⟨h11, _⟩ | ⟨h12, _⟩ <;>
        rcases hy_or v₂ hv₂.1 hv₂.2 with ⟨h21, _⟩ | ⟨h22, _⟩
      · exact absurd (hinj1 v₁ hv₁.1 v₂ hv₂.1 (h11.trans h21.symm)) hne
      · exact ⟨(v₁, v₂), Finset.mem_offDiag.mpr ⟨hv₁.1, hv₂.1, hne⟩, Prod.ext h11 h22⟩
      · exact ⟨(v₂, v₁), Finset.mem_offDiag.mpr ⟨hv₂.1, hv₁.1, hne.symm⟩, Prod.ext h21 h12⟩
      · exact absurd (hinj2 v₁ hv₁.1 v₂ hv₂.1 (h12.trans h22.symm)) hne
    have hU2_card : #U2 ≤ #W * (#W - 1) := by
      calc
        #U2 ≤ #(W.offDiag.image fun p ↦ (p.1.1, p.2.2)) := Finset.card_le_card hU2_sub
        _ ≤ #W.offDiag := Finset.card_image_le
        _ = #W * (#W - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hsum_deg : ∑ y ∈ U, deg y ≤ #U + #U2 := by
      calc
        ∑ y ∈ U, deg y ≤ ∑ y ∈ U, (1 + if 2 ≤ deg y then 1 else 0) :=
            Finset.sum_le_sum fun y hy ↦ by have := hdeg_le2 y hy; split_ifs <;> omega
        _ = ∑ _y ∈ U, 1 + ∑ y ∈ U, (if 2 ≤ deg y then 1 else 0) := Finset.sum_add_distrib
        _ = #U + #U2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    omega
  change bpReqBlack r a b #W ≤ #U
  rw [bpReqBlack, max_le_iff]
  omega

/-- Elementary connected-component growth operator on a finite trigger set `V` under
`periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w) ≤ ρ`. -/
private def bpGrowComp (ρ n : ℕ) (dir : Bool) (V : Finset (ℤ × ℤ)) (v₀ : ℤ × ℤ) :
    ℕ → Finset (ℤ × ℤ)
  | 0 => {v₀}
  | k + 1 =>
    let G := bpGrowComp ρ n dir V v₀ k
    G ∪ V.filter fun w ↦ ∃ u ∈ G, periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w) ≤ ρ

private lemma bpGrowComp_subset (ρ n : ℕ) (dir : Bool) {V : Finset (ℤ × ℤ)} {v₀ : ℤ × ℤ}
    (hv₀ : v₀ ∈ V) (k : ℕ) : bpGrowComp ρ n dir V v₀ k ⊆ V := by
  induction k with
  | zero => exact Finset.singleton_subset_iff.mpr hv₀
  | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

private lemma bpGrowComp_mono (ρ n : ℕ) (dir : Bool) (V : Finset (ℤ × ℤ)) (v₀ : ℤ × ℤ) :
    Monotone (bpGrowComp ρ n dir V v₀) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

private lemma bpGrowComp_dist_le {ρ n : ℕ} (hn : 1 ≤ n) (dir : Bool) (V : Finset (ℤ × ℤ))
    (v₀ : ℤ × ℤ) (k : ℕ) :
    ∀ u ∈ bpGrowComp ρ n dir V v₀ k,
      periodicDist n (bpPerpCoord dir v₀) (bpPerpCoord dir u) ≤ k * ρ := by
  induction k with
  | zero =>
    intro u hu
    rw [bpGrowComp, Finset.mem_singleton] at hu
    subst hu; simp
  | succ k ih =>
    intro u hu
    rw [bpGrowComp, Finset.mem_union] at hu
    rcases hu with hu' | hu'
    · exact (ih u hu').trans (Nat.mul_le_mul_right ρ (Nat.le_succ k))
    · obtain ⟨_, w, hw, hdist⟩ := Finset.mem_filter.mp hu'
      have h1 := ih w hw
      have htri := periodicDist_triangle hn (bpPerpCoord dir v₀) (bpPerpCoord dir w)
        (bpPerpCoord dir u)
      calc
        periodicDist n (bpPerpCoord dir v₀) (bpPerpCoord dir u)
          ≤ periodicDist n (bpPerpCoord dir v₀) (bpPerpCoord dir w) +
              periodicDist n (bpPerpCoord dir w) (bpPerpCoord dir u) := htri
        _ ≤ k * ρ + ρ := Nat.add_le_add h1 hdist
        _ = (k + 1) * ρ := by ring

private lemma exists_closed_component {ρ n : ℕ} (hn : 1 ≤ n) (dir : Bool)
    {V : Finset (ℤ × ℤ)} (hV : V.Nonempty) :
    ∃ W : Finset (ℤ × ℤ), W.Nonempty ∧ W ⊆ V ∧
      (∀ u ∈ W, ∀ w ∈ V \ W, ρ < periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w)) ∧
      (∀ u ∈ W, ∀ w ∈ W,
        periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w) ≤ 2 * (#W - 1) * ρ) := by
  obtain ⟨v₀, hv₀⟩ := hV
  have hex : ∃ k : ℕ, bpGrowComp ρ n dir V v₀ (k + 1) = bpGrowComp ρ n dir V v₀ k := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ k, k + 1 ≤ #(bpGrowComp ρ n dir V v₀ k) := fun k ↦ by
      induction k with
      | zero => simp [bpGrowComp]
      | succ k ih =>
        have hsub : bpGrowComp ρ n dir V v₀ k ⊆ bpGrowComp ρ n dir V v₀ (k + 1) :=
          Finset.subset_union_left
        have hlt : #(bpGrowComp ρ n dir V v₀ k) < #(bpGrowComp ρ n dir V v₀ (k + 1)) :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (hnone k).symm⟩)
        omega
    have hle := Finset.card_le_card (bpGrowComp_subset ρ n dir hv₀ #V)
    have hge := hstrict #V
    omega
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_eq : bpGrowComp ρ n dir V v₀ (k₀ + 1) = bpGrowComp ρ n dir V v₀ k₀ := Nat.find_spec hex
  let W : Finset (ℤ × ℤ) := bpGrowComp ρ n dir V v₀ k₀
  have hcard_ge : k₀ + 1 ≤ #W := by
    have haux : ∀ j ≤ k₀, j + 1 ≤ #(bpGrowComp ρ n dir V v₀ j) := fun j ↦ by
      induction j with
      | zero => intro _; simp [bpGrowComp]
      | succ j ih =>
        intro hj
        have hne : bpGrowComp ρ n dir V v₀ (j + 1) ≠ bpGrowComp ρ n dir V v₀ j :=
          Nat.find_min hex (by omega)
        have hlt : #(bpGrowComp ρ n dir V v₀ j) < #(bpGrowComp ρ n dir V v₀ (j + 1)) :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hne.symm⟩)
        have := ih (by omega)
        omega
    exact haux k₀ le_rfl
  refine ⟨W, ⟨v₀, bpGrowComp_mono ρ n dir V v₀ (Nat.zero_le k₀) (Finset.mem_singleton_self v₀)⟩,
    bpGrowComp_subset ρ n dir hv₀ k₀, ?_, ?_⟩
  · intro u hu w hw
    rw [Finset.mem_sdiff] at hw
    by_contra hle
    push Not at hle
    have hw' : w ∈ bpGrowComp ρ n dir V v₀ (k₀ + 1) := by
      rw [bpGrowComp, Finset.mem_union]
      exact Or.inr (Finset.mem_filter.mpr ⟨hw.1, u, hu, hle⟩)
    rw [hk₀_eq] at hw'
    exact hw.2 hw'
  · intro u hu w hw
    have hu_d := bpGrowComp_dist_le hn dir V v₀ k₀ u hu
    have hw_d := bpGrowComp_dist_le hn dir V v₀ k₀ w hw
    have htri := periodicDist_triangle hn (bpPerpCoord dir u) (bpPerpCoord dir v₀)
      (bpPerpCoord dir w)
    rw [periodicDist_symm n (bpPerpCoord dir u) (bpPerpCoord dir v₀)] at htri
    have hk_le : k₀ ≤ #W - 1 := by omega
    calc
      periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w)
        ≤ k₀ * ρ + k₀ * ρ := htri.trans (Nat.add_le_add hu_d hw_d)
      _ = 2 * k₀ * ρ := by ring
      _ ≤ 2 * (#W - 1) * ρ := Nat.mul_le_mul_right ρ (Nat.mul_le_mul_left 2 hk_le)

/-- Partition of any nonempty trigger set `V` into `q` nonempty pairwise-separated connected
components (`1 ≤ q ≤ #V`), each with perpendicular diameter at most `2 * (#W_i - 1) * ρ`. -/
theorem exists_comp_partition {ρ n : ℕ} (hn : 1 ≤ n) (dir : Bool)
    (V : Finset (ℤ × ℤ)) (hV : V.Nonempty) :
    ∃ (q : ℕ) (W : Fin q → Finset (ℤ × ℤ)),
      1 ≤ q ∧ q ≤ #V ∧
      (∀ i, (W i).Nonempty) ∧
      (Finset.univ.biUnion W = V) ∧
      (∀ i j, i ≠ j → ∀ u ∈ W i, ∀ w ∈ W j,
        ρ < periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w)) ∧
      (∀ i, ∀ u ∈ W i, ∀ w ∈ W i,
        periodicDist n (bpPerpCoord dir u) (bpPerpCoord dir w) ≤ 2 * (#(W i) - 1) * ρ) := by
  classical
  induction hcard : #V using Nat.strong_induction_on generalizing V with
  | _ N ih =>
    obtain ⟨W₀, hW₀_ne, hW₀_sub, hW₀_sep, hW₀_diam⟩ := exists_closed_component hn dir hV
    by_cases hrem : (V \ W₀).Nonempty
    · have hlt : #(V \ W₀) < N := by
        rw [← hcard, Finset.card_sdiff_of_subset hW₀_sub]
        have hpos := Finset.card_pos.mpr hW₀_ne
        have hle := Finset.card_le_card hW₀_sub
        omega
      obtain ⟨q', W', hq'1, hq'le, hW'ne, hW'uni, hW'sep, hW'diam⟩ := ih _ hlt (V \ W₀) hrem rfl
      refine ⟨q' + 1, Fin.cons W₀ W', by omega, ?_, ?_, ?_, ?_, ?_⟩
      · have hpos := Finset.card_pos.mpr hW₀_ne
        rw [Finset.card_sdiff_of_subset hW₀_sub] at hq'le
        have hle := Finset.card_le_card hW₀_sub
        omega
      · intro i; refine Fin.cases hW₀_ne hW'ne i
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
        have hx' : (∃ i : Fin q', x ∈ W' i) ↔ x ∈ V \ W₀ := by
          rw [← hW'uni]; simp
        rw [hx', Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hW₀_sub hx) (fun hx ↦ hx.1),
          fun hx ↦ if hx0 : x ∈ W₀ then Or.inl hx0 else Or.inr ⟨hx, hx0⟩⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact (hij rfl).elim
        · intro u hu w hw
          have hw' : w ∈ V \ W₀ := hW'uni ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hw⟩
          exact hW₀_sep u hu w hw'
        · intro u hu w hw
          have hu' : u ∈ V \ W₀ := hW'uni ▸ Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hu⟩
          rw [periodicDist_symm]
          exact hW₀_sep w hw u hu'
        · exact hW'sep i' j' (fun h ↦ hij (congrArg Fin.succ h))
      · intro i; refine Fin.cases hW₀_diam hW'diam i
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
      have hW₀_eq : W₀ = V := Finset.Subset.antisymm hW₀_sub hrem
      refine ⟨1, fun _ ↦ W₀, le_rfl, hcard ▸ Finset.card_pos.mpr hV, fun _ ↦ hW₀_ne, ?_, ?_,
        fun _ ↦ hW₀_diam⟩
      · ext x; simp [hW₀_eq]
      · intro i j hij; exact (hij (Subsingleton.elim i j)).elim

end TriggerGeometry

/-! ### 2. Exponent algebra for multi-component configurations -/

section ConfigExponents

private lemma sum_mul_sub_one_le {q : ℕ} (s : Fin q → ℕ) :
    (∑ i : Fin q, (s i : ℝ) * ((s i : ℝ) - 1)) ≤
      (∑ i : Fin q, (s i : ℝ)) * ((∑ i : Fin q, (s i : ℝ)) - 1) := by
  have hsq : ∑ i : Fin q, (s i : ℝ) ^ 2 ≤ (∑ i : Fin q, (s i : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (s j)) (Finset.mem_univ i))
      (Nat.cast_nonneg (s i))
  have h1 : (∑ i : Fin q, (s i : ℝ) * ((s i : ℝ) - 1)) =
      (∑ i : Fin q, (s i : ℝ) ^ 2) - ∑ i : Fin q, (s i : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  linarith

/-- Exponent bound for Possibility 1 (`isNewMain = true`): bounded by both `β(a + ∑ s_i)` and
`β(ℓ + 1)` whenever `1 ≤ ∑ s_i` and `a + ∑ s_i ≤ m̂ + 1`. -/
private lemma config_exp_case1_le {r a ℓ q : ℕ} (hr : 2 ≤ r)
    (ha : a ≤ bootstrapMHat r) (hℓ : ℓ ≤ bootstrapMHat r)
    (s b : Fin q → ℕ) (hs1 : ∀ i, 1 ≤ s i) (hb : ∀ i, b i ≤ bootstrapMHat r)
    (hk1 : 1 ≤ ∑ i : Fin q, s i) (hak : a + ∑ i : Fin q, s i ≤ bootstrapMHat r + 1) :
    let E := bootstrapBeta r (max a ℓ) +
      ∑ i : Fin q, (bootstrapBeta r (b i) - (bpReqBlack r a (b i) (s i) : ℝ))
    E ≤ bootstrapBeta r (a + ∑ i : Fin q, s i) ∧ E ≤ bootstrapBeta r (ℓ + 1) := by
  intro E
  have hsi_le : ∀ i, s i ≤ bootstrapMHat r + 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j)) (Finset.mem_univ i)).trans (by omega)
  have hcomp : ∀ i : Fin q,
      bootstrapBeta r (b i) - (bpReqBlack r a (b i) (s i) : ℝ) ≤
        (s i : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
          (s i : ℝ) * ((s i : ℝ) - 1) / 2 := fun i ↦
    component_exponent_le_step hr ha (hb i) (hs1 i) (hsi_le i) bpReqBlack_two_mul
      bpReqBlack_add_grid
  let k : ℕ := ∑ i : Fin q, s i
  have hk_cast : (k : ℝ) = ∑ i : Fin q, (s i : ℝ) := by simp [k]
  have hsum_le : ∑ i : Fin q, (bootstrapBeta r (b i) - (bpReqBlack r a (b i) (s i) : ℝ)) ≤
      (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    calc
      ∑ i : Fin q, (bootstrapBeta r (b i) - (bpReqBlack r a (b i) (s i) : ℝ))
        ≤ ∑ i : Fin q, ((s i : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
            (s i : ℝ) * ((s i : ℝ) - 1) / 2) := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (∑ i : Fin q, (s i : ℝ)) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
            (∑ i : Fin q, (s i : ℝ) * ((s i : ℝ) - 1)) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          rw [hk_cast]
          linarith [sum_mul_sub_one_le s]
  have hbeta_max : bootstrapBeta r (max a ℓ) ≤ bootstrapBeta r a :=
    bootstrapBeta_antiOn (by omega) (Set.mem_Iic.mpr (by omega))
      (Set.mem_Iic.mpr (by omega)) (le_max_left a ℓ)
  have hle_ak : E ≤ bootstrapBeta r (a + k) := by
    rw [bootstrapBeta_add_eq]
    dsimp only [E]
    linarith
  refine ⟨hle_ak, ?_⟩
  rcases le_or_gt ℓ a with hℓa | haℓ
  · exact hle_ak.trans (bootstrapBeta_antiOn (by omega)
      (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hak) (by omega))
  · have hmax_eq : max a ℓ = ℓ := max_eq_right haℓ.le
    have hstep_neg : ((k : ℝ) - 1) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r + (k : ℝ) / 2) ≤ 0 := by
      rcases eq_or_lt_of_le hk1 with hk_eq | hk2
      · have hk1' : k = 1 := hk_eq.symm; rw [hk1']; simp
      · have hak_m : a + k - 1 ≤ bootstrapMHat r := by omega
        have hpos := sub_bootstrapGamma_pos_of_le_bootstrapMHat (by omega : 1 ≤ r) hak_m
        have hcast : ((a + k - 1 : ℕ) : ℝ) = (a : ℝ) + (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [hcast] at hpos
        have hk2_R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hdiff := bootstrapBeta_sub_succ r ℓ
    have haℓ_R : (a : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast haℓ.le
    have hE_le : E ≤ bootstrapBeta r ℓ +
        (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      dsimp only [E]; rw [hmax_eq]; linarith
    have hid : (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (k : ℝ) * ((k : ℝ) - 1) / 2 =
        ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
          ((k : ℝ) - 1) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r + (k : ℝ) / 2) := by ring
    linarith

/-- Exponent bound for Possibility 2 (`isNewMain = false`): for `ℓ = 0`, bounded by
`β(a + ∑ s_i)`; for `1 ≤ ℓ`, bounded by BOTH `β(a + ∑ s_i)` and `β(ℓ + 1)`. -/
private lemma config_exp_case2_le {r a ℓ q : ℕ} (hr : 2 ≤ r)
    (ha : a ≤ bootstrapMHat r) (hℓ : ℓ ≤ bootstrapMHat r) (hq : 1 ≤ q)
    (s b : Fin q → ℕ) (hs1 : ∀ i, 1 ≤ s i) (hb : ∀ i, b i ≤ bootstrapMHat r)
    (hak : a + ∑ i : Fin q, s i ≤ bootstrapMHat r + 1) :
    let E := bootstrapBeta r a +
      ∑ i : Fin q, (bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ))
    E ≤ bootstrapBeta r (a + ∑ i : Fin q, s i) ∧ E ≤ bootstrapBeta r (ℓ + 1) := by
  intro E
  have hsi_le : ∀ i, s i ≤ bootstrapMHat r + 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j)) (Finset.mem_univ i)).trans (by omega)
  let k : ℕ := ∑ i : Fin q, s i
  have hk_cast : (k : ℝ) = ∑ i : Fin q, (s i : ℝ) := by simp [k]
  have hcomp_step : ∀ i : Fin q,
      bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ) ≤
        (s i : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
          (s i : ℝ) * ((s i : ℝ) - 1) / 2 := fun i ↦ by
    have hbi := hb i
    have hanti : bootstrapBeta r (max (b i) ℓ) ≤ bootstrapBeta r (b i) :=
      bootstrapBeta_antiOn (by omega) (Set.mem_Iic.mpr (by omega))
        (Set.mem_Iic.mpr (by omega)) (le_max_left (b i) ℓ)
    have hc := component_exponent_le_step hr ha hbi (hs1 i) (hsi_le i) bpReqBlack_two_mul
      bpReqBlack_add_grid
    linarith
  have hle_ak : E ≤ bootstrapBeta r (a + k) := by
    rw [bootstrapBeta_add_eq]
    dsimp only [E]
    have hsum : ∑ i : Fin q, (bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ)) ≤
        (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      calc
        ∑ i : Fin q, (bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ))
          ≤ ∑ i : Fin q, ((s i : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
              (s i : ℝ) * ((s i : ℝ) - 1) / 2) := Finset.sum_le_sum fun i _ ↦ hcomp_step i
        _ = (∑ i : Fin q, (s i : ℝ)) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
              (∑ i : Fin q, (s i : ℝ) * ((s i : ℝ) - 1)) / 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
            rw [hk_cast]; linarith [sum_mul_sub_one_le s]
    linarith
  have hle_succ : E ≤ bootstrapBeta r (ℓ + 1) := by
    have hcomp_del : ∀ i : Fin q,
        bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ) ≤
          (a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ := fun i ↦
      component_exponent_le_delta hr ha (hb i) hℓ (sub_le_bpReqBlack (hs1 i))
    have hneg : (a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ ≤ 0 := by
      have hℓ_dec := (lemma_bp_lb_dec r).2 ℓ hℓ
      have ha_pos := sub_bootstrapGamma_pos_of_le_bootstrapMHat (by omega : 1 ≤ r) ha
      linarith
    have hq_R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hmul_le : (q : ℝ) * ((a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ) ≤
        (a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ := by nlinarith
    have hsum_del : ∑ i : Fin q,
        (bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ)) ≤
        (a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ := by
      calc
        ∑ i : Fin q, (bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ))
          ≤ ∑ _i : Fin q, ((a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ) :=
              Finset.sum_le_sum fun i _ ↦ hcomp_del i
        _ = (q : ℝ) * ((a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ := hmul_le
    have ha_dec := (lemma_bp_lb_dec r).2 a ha
    have hdiff := bootstrapBeta_sub_succ r ℓ
    dsimp only [E]
    linarith
  exact ⟨hle_ak, hle_succ⟩

end ConfigExponents

/-! ### 3. Fixed-history FKG counting and Markov bound -/

section FixedHistoryFKG

/-- Expanded diameter for main-direction clumps adjacent to a $D$-clump. -/
def bpRowDiam (D ρ : ℕ) : ℕ := D + 2 * ρ

theorem bpRowDiam_def (D ρ : ℕ) : bpRowDiam D ρ = D + 2 * ρ := by rfl

/-- Expanded diameter for perpendicular-direction clumps around a trigger component. -/
noncomputable def bpColDiam (r ρ : ℕ) : ℕ := 2 * (bootstrapMHat r + 1) * ρ

theorem bpColDiam_def (r ρ : ℕ) : bpColDiam r ρ = 2 * (bootstrapMHat r + 1) * ρ := by rfl

/-- A round-$\ell$ history $h$ is $\delta$-good at $(r, \rho, n, D, p)$ if it has no
$(\hat{m} + 1)$-clumps of diameters `bpRowDiam D ρ` or `bpColDiam r ρ`, $n \le \delta p^{-\gamma}$,
and every $j$-clump and new $j$-clump count ($1 \le j \le \hat{m}$) obeys the round-$\ell$
inductive bound with prefactor $\delta$. -/
def IsGoodBpHistory (r ρ n D ℓ : ℕ) (p : unitInterval) (δ : ℝ)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ) : Prop :=
  let st := h (Fin.last ℓ)
  let Dr := bpRowDiam D ρ
  let Dc := bpColDiam r ρ
  let mhat := bootstrapMHat r
  (#(periodicClumpsIn n Dr (mhat + 1) st.1) = 0 ∧
    #(periodicClumpsIn n Dr (mhat + 1) st.2) = 0) ∧
  (#(periodicClumpsIn n Dc (mhat + 1) st.1) = 0 ∧
    #(periodicClumpsIn n Dc (mhat + 1) st.2) = 0) ∧
  ((n : ℝ) ≤ δ * (p : ℝ) ^ (-bootstrapGamma r)) ∧
  (∀ j, 1 ≤ j → j ≤ mhat →
    ((#(periodicClumpsIn n Dr j st.1) + #(periodicClumpsIn n Dr j st.2) : ℕ) : ℝ) ≤
      δ * (p : ℝ) ^ (-bootstrapBeta r j) ∧
    ((#(periodicClumpsIn n Dc j st.1) + #(periodicClumpsIn n Dc j st.2) : ℕ) : ℝ) ≤
      δ * (p : ℝ) ^ (-bootstrapBeta r j)) ∧
  (∀ hℓ1 : 1 ≤ ℓ,
    let stp := h ⟨ℓ - 1, by omega⟩
    ∀ j, 1 ≤ j → j ≤ mhat →
      ((#(periodicClumpsIn n Dr j st.1 \ periodicClumpsIn n Dr j stp.1) +
        #(periodicClumpsIn n Dr j st.2 \ periodicClumpsIn n Dr j stp.2) : ℕ) : ℝ) ≤
        δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ)) ∧
      ((#(periodicClumpsIn n Dc j st.1 \ periodicClumpsIn n Dc j stp.1) +
        #(periodicClumpsIn n Dc j st.2 \ periodicClumpsIn n Dc j stp.2) : ℕ) : ℝ) ≤
        δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ)))

theorem isGoodBpHistory_def (r ρ n D ℓ : ℕ) (p : unitInterval) (δ : ℝ)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ) :
    IsGoodBpHistory r ρ n D ℓ p δ h ↔
      let st := h (Fin.last ℓ)
      let Dr := bpRowDiam D ρ
      let Dc := bpColDiam r ρ
      let mhat := bootstrapMHat r
      (#(periodicClumpsIn n Dr (mhat + 1) st.1) = 0 ∧
        #(periodicClumpsIn n Dr (mhat + 1) st.2) = 0) ∧
      (#(periodicClumpsIn n Dc (mhat + 1) st.1) = 0 ∧
        #(periodicClumpsIn n Dc (mhat + 1) st.2) = 0) ∧
      ((n : ℝ) ≤ δ * (p : ℝ) ^ (-bootstrapGamma r)) ∧
      (∀ j, 1 ≤ j → j ≤ mhat →
        ((#(periodicClumpsIn n Dr j st.1) + #(periodicClumpsIn n Dr j st.2) : ℕ) : ℝ) ≤
          δ * (p : ℝ) ^ (-bootstrapBeta r j) ∧
        ((#(periodicClumpsIn n Dc j st.1) + #(periodicClumpsIn n Dc j st.2) : ℕ) : ℝ) ≤
          δ * (p : ℝ) ^ (-bootstrapBeta r j)) ∧
      (∀ hℓ1 : 1 ≤ ℓ,
        let stp := h ⟨ℓ - 1, by omega⟩
        ∀ j, 1 ≤ j → j ≤ mhat →
          ((#(periodicClumpsIn n Dr j st.1 \ periodicClumpsIn n Dr j stp.1) +
            #(periodicClumpsIn n Dr j st.2 \ periodicClumpsIn n Dr j stp.2) : ℕ) : ℝ) ≤
            δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ)) ∧
          ((#(periodicClumpsIn n Dc j st.1 \ periodicClumpsIn n Dc j stp.1) +
            #(periodicClumpsIn n Dc j st.2 \ periodicClumpsIn n Dc j stp.2) : ℕ) : ℝ) ≤
            δ * (p : ℝ) ^ (-bootstrapBeta r (max j ℓ))) := by
  exact Iff.rfl

/-- Finite index type of bootstrap lower-bound trigger configurations. -/
abbrev BpConfigType (mhat : ℕ) :=
  (Fin (mhat + 1) × Bool) ×
    Σ q : Fin (mhat + 2), (Fin q.1 → Fin (mhat + 2)) × (Fin q.1 → Fin (mhat + 1))

/-- Canonical minimum anchor coordinate of a nonempty finite set of integers (0 if empty). -/
def bpAnchor (S : Finset ℤ) : ℤ := if h : S.Nonempty then S.min' h else 0
theorem bpAnchor_mem {S : Finset ℤ} (hS : S.Nonempty) : bpAnchor S ∈ S := by
  simp only [bpAnchor, hS, ↓reduceDIte]; exact Finset.min'_mem S hS

/-- Candidate line/clump pool of size `j` (optionally restricted to newly formed clumps). -/
noncomputable def bpLinePool (n diam j : ℕ) (isNew : Bool) (P Pprev : Finset ℤ) :
    Finset (ℤ × Finset ℤ) :=
  if j = 0 then (Finset.Ico (0 : ℤ) n).image fun y ↦ (y, ∅)
  else
    let C := if isNew then periodicClumpsIn n diam j P \ periodicClumpsIn n diam j Pprev
             else periodicClumpsIn n diam j P
    C.image fun A ↦ (bpAnchor A, A)

theorem bpLinePool_zero (n diam : ℕ) (isNew : Bool) (P Pprev : Finset ℤ) :
    bpLinePool n diam 0 isNew P Pprev = (Finset.Ico (0 : ℤ) n).image fun y ↦ (y, ∅) := by
  simp [bpLinePool]

theorem bpLinePool_pos {n diam j : ℕ} (hj : j ≠ 0) (isNew : Bool) (P Pprev : Finset ℤ) :
    bpLinePool n diam j isNew P Pprev =
      (if isNew then periodicClumpsIn n diam j P \ periodicClumpsIn n diam j Pprev
       else periodicClumpsIn n diam j P).image fun A ↦ (bpAnchor A, A) := by
  simp [bpLinePool, hj]

private lemma card_bpLinePool_zero (n diam : ℕ) (isNew : Bool) (P Pprev : Finset ℤ) :
    #(bpLinePool n diam 0 isNew P Pprev) ≤ n := by
  simp only [bpLinePool, ↓reduceIte]
  exact Finset.card_image_le.trans (by simp)

private lemma card_bpLinePool_pos {n diam j : ℕ} (hj : 1 ≤ j) (isNew : Bool) (P Pprev : Finset ℤ) :
    #(bpLinePool n diam j isNew P Pprev) ≤
      if isNew then #(periodicClumpsIn n diam j P \ periodicClumpsIn n diam j Pprev)
      else #(periodicClumpsIn n diam j P) := by
  have hj0 : j ≠ 0 := by omega
  simp only [bpLinePool, hj0, ↓reduceIte]
  split_ifs <;> exact Finset.card_image_le

/-- Local periodic geometric box around anchor coordinates `(y₀, x₀)` in orientation `dir`. -/
noncomputable def bpGeomBox (r ρ n D : ℕ) (dir : Bool) (y₀ x₀ : ℤ) : Finset (ℤ × ℤ) :=
  ((periodicBall n (D + ρ) y₀) ×ˢ (periodicBall n ((2 * bootstrapMHat r + 1) * ρ) x₀)).image
    fun p ↦ bpMkVertex dir p.1 p.2

theorem mem_bpGeomBox {r ρ n D : ℕ} {dir : Bool} {y₀ x₀ : ℤ} {v : ℤ × ℤ} :
    v ∈ bpGeomBox r ρ n D dir y₀ x₀ ↔
      ∃ p ∈ periodicBall n (D + ρ) y₀ ×ˢ periodicBall n ((2 * bootstrapMHat r + 1) * ρ) x₀,
        bpMkVertex dir p.1 p.2 = v := by
  simp [bpGeomBox]

private noncomputable def bpBoxCardBound (r ρ D : ℕ) : ℕ :=
  (2 * (D + ρ) + 1) * (2 * ((2 * bootstrapMHat r + 1) * ρ) + 1)

private lemma card_bpGeomBox_le (r ρ n D : ℕ) (dir : Bool) (y₀ x₀ : ℤ) :
    #(bpGeomBox r ρ n D dir y₀ x₀) ≤ bpBoxCardBound r ρ D := by
  calc
    #(bpGeomBox r ρ n D dir y₀ x₀)
      ≤ #(periodicBall n (D + ρ) y₀ ×ˢ periodicBall n ((2 * bootstrapMHat r + 1) * ρ) x₀) :=
        Finset.card_image_le
    _ = #(periodicBall n (D + ρ) y₀) * #(periodicBall n ((2 * bootstrapMHat r + 1) * ρ) x₀) :=
        Finset.card_product _ _
    _ ≤ bpBoxCardBound r ρ D :=
        Nat.mul_le_mul (card_periodicBall_le _ _ _) (card_periodicBall_le _ _ _)

private lemma bpGeomBox_subset_latticeBox2D (r ρ n D : ℕ) (dir : Bool) (y₀ x₀ : ℤ) :
    bpGeomBox r ρ n D dir y₀ x₀ ⊆ latticeBox2D n := by
  intro v hv
  rw [bpGeomBox, Finset.mem_image] at hv
  obtain ⟨⟨y, x⟩, hyx, rfl⟩ := hv
  rw [Finset.mem_product, mem_periodicBall, mem_periodicBall] at hyx
  exact (bpMkVertex_mem_box dir).mpr ⟨hyx.1.1, hyx.2.1⟩

/-- Admissible tuples of separated trigger-component vertex sets inside local geometric boxes. -/
noncomputable def bpCompChoices (r ρ n D : ℕ) (dir : Bool) (q : ℕ) (s : Fin q → ℕ)
    (y₀ : ℤ) (x₀ : Fin q → ℤ) : Finset (Fin q → Finset (ℤ × ℤ)) :=
  (Fintype.piFinset fun i : Fin q ↦ (bpGeomBox r ρ n D dir y₀ (x₀ i)).powersetCard (s i)).filter
    fun W ↦ ∀ i j, i ≠ j → ∀ v ∈ W i, ∀ w ∈ W j,
      bpMainCoord dir v ≠ bpMainCoord dir w ∧
        ρ < periodicDist n (bpPerpCoord dir v) (bpPerpCoord dir w)

theorem mem_bpCompChoices {r ρ n D : ℕ} {dir : Bool} {q : ℕ} {s : Fin q → ℕ}
    {y₀ : ℤ} {x₀ : Fin q → ℤ} {W : Fin q → Finset (ℤ × ℤ)} :
    W ∈ bpCompChoices r ρ n D dir q s y₀ x₀ ↔
      (∀ i, W i ⊆ bpGeomBox r ρ n D dir y₀ (x₀ i) ∧ #(W i) = s i) ∧
      (∀ i j, i ≠ j → ∀ v ∈ W i, ∀ w ∈ W j,
        bpMainCoord dir v ≠ bpMainCoord dir w ∧
          ρ < periodicDist n (bpPerpCoord dir v) (bpPerpCoord dir w)) := by
  simp [bpCompChoices, Fintype.mem_piFinset, Finset.mem_powersetCard]

private lemma card_bpCompChoices_le (r ρ n D : ℕ) (dir : Bool) (q : ℕ) (s : Fin q → ℕ)
    (y₀ : ℤ) (x₀ : Fin q → ℤ) :
    #(bpCompChoices r ρ n D dir q s y₀ x₀) ≤ bpBoxCardBound r ρ D ^ (∑ i : Fin q, s i) := by
  calc
    #(bpCompChoices r ρ n D dir q s y₀ x₀)
      ≤ #(Fintype.piFinset fun i : Fin q ↦ (bpGeomBox r ρ n D dir y₀ (x₀ i)).powersetCard (s i)) :=
        Finset.card_filter_le _ _
    _ = ∏ i : Fin q, #((bpGeomBox r ρ n D dir y₀ (x₀ i)).powersetCard (s i)) :=
        Fintype.card_piFinset _
    _ ≤ ∏ i : Fin q, bpBoxCardBound r ρ D ^ (s i) := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_bpGeomBox_le ..) _)
    _ = bpBoxCardBound r ρ D ^ (∑ i : Fin q, s i) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Event that each trigger component `W i` has enough non-blue black sites in its neighborhood. -/
def bpTrigEvent (r ρ n a : ℕ) (st : Finset ℤ × Finset ℤ) {q : ℕ} (s b : Fin q → ℕ)
    (W : Fin q → Finset (ℤ × ℤ)) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | ∀ i : Fin q, ∃ U : Finset (ℤ × ℤ),
    U ⊆ bpCompNonBlueNhd ρ n st (W i) ∧ #U = bpReqBlack r a (b i) (s i) ∧
      (U : Set (ℤ × ℤ)) ⊆ ξ₀}

theorem mem_bpTrigEvent {r ρ n a : ℕ} {st : Finset ℤ × Finset ℤ} {q : ℕ} {s b : Fin q → ℕ}
    {W : Fin q → Finset (ℤ × ℤ)} {ξ₀ : Set (ℤ × ℤ)} :
    ξ₀ ∈ bpTrigEvent r ρ n a st s b W ↔
      ∀ i : Fin q, ∃ U : Finset (ℤ × ℤ),
        U ⊆ bpCompNonBlueNhd ρ n st (W i) ∧ #U = bpReqBlack r a (b i) (s i) ∧
          (U : Set (ℤ × ℤ)) ⊆ ξ₀ := by
  exact Iff.rfl

theorem measurableSet_bpTrigEvent (r ρ n a : ℕ) (st : Finset ℤ × Finset ℤ) {q : ℕ}
    (s b : Fin q → ℕ) (W : Fin q → Finset (ℤ × ℤ)) :
    MeasurableSet (bpTrigEvent r ρ n a st s b W) := by
  have heq : bpTrigEvent r ρ n a st s b W =
      ⋂ i : Fin q, ⋃ U ∈ (bpCompNonBlueNhd ρ n st (W i)).powersetCard (bpReqBlack r a (b i) (s i)),
        {ξ₀ : Set (ℤ × ℤ) | (U : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    ext ξ₀
    simp only [bpTrigEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Finset.mem_powersetCard]
    exact forall_congr' fun _ ↦ ⟨fun ⟨U, h1, h2, h3⟩ ↦ ⟨U, ⟨h1, h2⟩, h3⟩,
      fun ⟨U, ⟨h1, h2⟩, h3⟩ ↦ ⟨U, h1, h2, h3⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ Finset.measurableSet_biUnion _ fun U _ ↦
    measurableSet_subset_finset U

/-- Fixed-history FKG upper bound on the probability of a single trigger-component configuration
`W` intersected with the history event `F_h`. -/
private lemma prob_bpTrigEvent_inter_history_le {r ρ n D ℓ a q : ℕ} (hn : 1 ≤ n) (dir : Bool)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ) {s b : Fin q → ℕ}
    (hs_le : ∀ i, s i ≤ bootstrapMHat r + 1) {y₀ : ℤ} {x₀ : Fin q → ℤ}
    {W : Fin q → Finset (ℤ × ℤ)} (hW : W ∈ bpCompChoices r ρ n D dir q s y₀ x₀)
    (p : unitInterval) :
    let st := h (Fin.last ℓ)
    let Fh := {ξ₀ : Set (ℤ × ℤ) | bpCompHistory r ρ n ξ₀ ℓ = h}
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (bpTrigEvent r ρ n a st s b W ∩ Fh) ≤
      ((2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q *
        (p : ℝ) ^ (∑ i : Fin q, bpReqBlack r a (b i) (s i)) *
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real Fh := by
  intro st Fh
  let Upool : Finset (Fin q → Finset (ℤ × ℤ)) :=
    Fintype.piFinset fun i : Fin q ↦
      (bpCompNonBlueNhd ρ n st (W i)).powersetCard (bpReqBlack r a (b i) (s i))
  have hW_mem := Finset.mem_filter.mp hW
  have hW_pi := Fintype.mem_piFinset.mp hW_mem.1
  have hW_box : ∀ i, ∀ v ∈ W i, v ∈ latticeBox2D n := fun i v hv ↦
    bpGeomBox_subset_latticeBox2D r ρ n D dir y₀ (x₀ i)
      ((Finset.mem_powersetCard.mp (hW_pi i)).1 hv)
  have hdisj_N : Pairwise (Function.onFun Disjoint fun i : Fin q ↦ bpCompNonBlueNhd ρ n st (W i)) :=
    fun i j hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro y hyi hyj
      obtain ⟨⟨v, hv, hyv⟩, _⟩ := mem_bpCompNonBlueNhd.mp hyi
      obtain ⟨⟨w, hw, hyw⟩, _⟩ := mem_bpCompNonBlueNhd.mp hyj
      have hsep := hW_mem.2 i j hij v hv w hw
      exact Finset.disjoint_left.mp
        (disjoint_crossPeriodicNhd_of_sep hn dir (hW_box i v hv) (hW_box j w hw) hsep.1 hsep.2)
        (Finset.mem_of_mem_erase hyv) (Finset.mem_of_mem_erase hyw)
  have hsub_uni : bpTrigEvent r ρ n a st s b W ∩ Fh ⊆
      ⋃ U ∈ Upool, ({ξ₀ : Set (ℤ × ℤ) | ((Finset.univ.biUnion U : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆
        ξ₀} ∩ Fh) := by
    intro ξ₀ ⟨hT, hF⟩
    choose U hU using hT
    refine Set.mem_iUnion₂.mpr ⟨U, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_powersetCard.mpr ⟨(hU i).1, (hU i).2.1⟩, ?_, hF⟩
    intro y hy
    rw [Finset.mem_coe, Finset.mem_biUnion] at hy
    obtain ⟨i, _, hyi⟩ := hy
    exact (hU i).2.2 (Finset.mem_coe.mpr hyi)
  have hterm : ∀ U ∈ Upool,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          ({ξ₀ : Set (ℤ × ℤ) | ((Finset.univ.biUnion U : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩
            Fh) ≤
        (p : ℝ) ^ (∑ i : Fin q, bpReqBlack r a (b i) (s i)) *
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real Fh := fun U hU ↦ by
    have hU_pi := Fintype.mem_piFinset.mp hU
    let L : Set (ℤ × ℤ) := bpCompBlueSet n st.1 st.2
    let Uall : Finset (ℤ × ℤ) := Finset.univ.biUnion U
    let EU : Set (Set (ℤ × ℤ)) := {ξ₀ | (Uall : Set (ℤ × ℤ)) ⊆ ξ₀}
    have hUall_compl : (Uall : Set (ℤ × ℤ)) ⊆ Lᶜ := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_biUnion] at hy
      obtain ⟨i, _, hyi⟩ := hy
      have hyN : y ∈ bpCompNonBlueNhd ρ n st (W i) := (Finset.mem_powersetCard.mp (hU_pi i)).1 hyi
      exact (mem_bpCompNonBlueNhd.mp hyN).2
    have hEU_dep : ∀ S : Set (ℤ × ℤ), S ∈ EU ↔ S ∩ Lᶜ ∈ EU := fun S ↦ by
      simp only [EU, Set.mem_ofPred_eq]
      exact ⟨fun hS y hy ↦ ⟨hS hy, hUall_compl hy⟩, fun hS y hy ↦ (hS hy).1⟩
    have hEU_upper : IsUpperSet EU := fun S T hST hS ↦ hS.trans hST
    have hfkg := setBernoulli_real_inter_le_mul_of_isUpperSet_of_lowerSlice L p
      (measurableSet_subset_finset Uall) (measurableSet_bpCompHistory_eq r ρ n ℓ h)
      hEU_upper hEU_dep
      (fun S T h1 h2 hT ↦ bpCompHistory_eq_of_eq_on_blue_of_subset_compl h1 h2 hT)
    have hcard_Uall : #Uall = ∑ i : Fin q, bpReqBlack r a (b i) (s i) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ (Finset.mem_powersetCard.mp (hU_pi i)).2
      · intro i _ j _ hij
        exact (hdisj_N hij).mono (Finset.mem_powersetCard.mp (hU_pi i)).1
          (Finset.mem_powersetCard.mp (hU_pi j)).1
    rw [setBernoulli_real_subset_finset p (Set.subset_univ _), hcard_Uall] at hfkg
    exact hfkg
  have hcard_Upool : (#Upool : ℝ) ≤ ((2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q := by
    have hnat : #Upool ≤ (2 ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q := by
      rw [Fintype.card_piFinset]
      calc
        ∏ i : Fin q, #((bpCompNonBlueNhd ρ n st (W i)).powersetCard (bpReqBlack r a (b i) (s i)))
          ≤ ∏ _i : Fin q, 2 ^ ((bootstrapMHat r + 1) * (4 * ρ + 2)) := by
            refine Finset.prod_le_prod fun i _ ↦ ?_
            have hW_card : #(W i) = s i := (Finset.mem_powersetCard.mp (hW_pi i)).2
            have hN_card : #(bpCompNonBlueNhd ρ n st (W i)) ≤ (bootstrapMHat r + 1) * (4 * ρ + 2) :=
              (card_bpCompNonBlueNhd_le ρ n st (W i)).trans
                (by rw [hW_card]; exact Nat.mul_le_mul_right _ (hs_le i))
            calc
              #((bpCompNonBlueNhd ρ n st (W i)).powersetCard _)
                = (#(bpCompNonBlueNhd ρ n st (W i))).choose _ := Finset.card_powersetCard _ _
              _ ≤ 2 ^ #(bpCompNonBlueNhd ρ n st (W i)) := Nat.choose_le_two_pow _ _
              _ ≤ 2 ^ ((bootstrapMHat r + 1) * (4 * ρ + 2)) :=
                  Nat.pow_le_pow_right (by decide) hN_card
        _ = (2 ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q := by simp
    exact_mod_cast hnat
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (bpTrigEvent r ρ n a st s b W ∩ Fh)
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ U ∈ Upool, ({ξ₀ : Set (ℤ × ℤ) |
            ((Finset.univ.biUnion U : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩ Fh)) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_uni)
    _ ≤ ∑ U ∈ Upool, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          ({ξ₀ : Set (ℤ × ℤ) | ((Finset.univ.biUnion U : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∩
            Fh) :=
        measureReal_biUnion_finset_le Upool _
    _ ≤ ∑ _U ∈ Upool, ((p : ℝ) ^ (∑ i : Fin q, bpReqBlack r a (b i) (s i)) *
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real Fh) := Finset.sum_le_sum hterm
    _ = (#Upool : ℝ) * ((p : ℝ) ^ (∑ i : Fin q, bpReqBlack r a (b i) (s i)) *
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real Fh) := by simp [nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q *
          ((p : ℝ) ^ (∑ i : Fin q, bpReqBlack r a (b i) (s i)) *
            (setBer((Set.univ : Set (ℤ × ℤ)), p)).real Fh) :=
        mul_le_mul_of_nonneg_right hcard_Upool
          (mul_nonneg (pow_nonneg (unitInterval.nonneg p) _) measureReal_nonneg)
    _ = ((2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q *
          (p : ℝ) ^ (∑ i : Fin q, bpReqBlack r a (b i) (s i)) *
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real Fh := by ring

/-- Valid configuration types contributing to a clump of target size `m` (or overflow `m̂ + 1`). -/
def bpValidType (r ℓ m : ℕ) (τ : BpConfigType (bootstrapMHat r)) : Prop :=
  let a := τ.1.1.1
  let isNewMain := τ.1.2
  let q := τ.2.1.1
  let s := fun i ↦ (τ.2.2.1 i).1
  let b := fun i ↦ (τ.2.2.2 i).1
  1 ≤ q ∧
  (∀ i, 1 ≤ s i) ∧
  m ≤ a + ∑ i, s i ∧
  a + ∑ i, s i ≤ bootstrapMHat r + 1 ∧
  (isNewMain = true → 1 ≤ ℓ ∧ 1 ≤ a) ∧
  (isNewMain = false → 1 ≤ ℓ → ∀ i, 1 ≤ b i)

theorem bpValidType_def (r ℓ m : ℕ) (τ : BpConfigType (bootstrapMHat r)) :
    bpValidType r ℓ m τ ↔
      1 ≤ τ.2.1.1 ∧
      (∀ i, 1 ≤ (τ.2.2.1 i).1) ∧
      m ≤ τ.1.1.1 + ∑ i, (τ.2.2.1 i).1 ∧
      τ.1.1.1 + ∑ i, (τ.2.2.1 i).1 ≤ bootstrapMHat r + 1 ∧
      (τ.1.2 = true → 1 ≤ ℓ ∧ 1 ≤ τ.1.1.1) ∧
      (τ.1.2 = false → 1 ≤ ℓ → ∀ i, 1 ≤ (τ.2.2.2 i).1) := by
  exact Iff.rfl

/-- Per-type witness count function on a fixed history `h` and configuration `ξ₀`. -/
noncomputable def bpTypeCount (r ρ n D ℓ : ℕ) (dir : Bool)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ)
    (τ : BpConfigType (bootstrapMHat r)) (ξ₀ : Set (ℤ × ℤ)) : ℝ :=
  let st := h (Fin.last ℓ)
  let stp := if hℓ : 1 ≤ ℓ then h ⟨ℓ - 1, by omega⟩ else (∅, ∅)
  let mainP := bpLinePool n (bpRowDiam D ρ) τ.1.1.1 (τ.1.2 && decide (1 ≤ ℓ))
    (bpMainLines dir st) (bpMainLines dir stp)
  let perpP := fun i : Fin τ.2.1.1 ↦
    bpLinePool n (bpColDiam r ρ) (τ.2.2.2 i).1 ((!τ.1.2) && decide (1 ≤ ℓ))
      (bpPerpLines dir st) (bpPerpLines dir stp)
  ∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
    ∑ W ∈ bpCompChoices r ρ n D dir τ.2.1.1 (fun i ↦ (τ.2.2.1 i).1) pA.1 (fun i ↦ (pB i).1),
      (bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1) (fun i ↦ (τ.2.2.2 i).1) W).indicator
        (1 : Set (ℤ × ℤ) → ℝ) ξ₀

theorem bpTypeCount_def (r ρ n D ℓ : ℕ) (dir : Bool)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ)
    (τ : BpConfigType (bootstrapMHat r)) (ξ₀ : Set (ℤ × ℤ)) :
    bpTypeCount r ρ n D ℓ dir h τ ξ₀ =
      let st := h (Fin.last ℓ)
      let stp := if hℓ : 1 ≤ ℓ then h ⟨ℓ - 1, by omega⟩ else (∅, ∅)
      let mainP := bpLinePool n (bpRowDiam D ρ) τ.1.1.1 (τ.1.2 && decide (1 ≤ ℓ))
        (bpMainLines dir st) (bpMainLines dir stp)
      let perpP := fun i : Fin τ.2.1.1 ↦
        bpLinePool n (bpColDiam r ρ) (τ.2.2.2 i).1 ((!τ.1.2) && decide (1 ≤ ℓ))
          (bpPerpLines dir st) (bpPerpLines dir stp)
      ∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
        ∑ W ∈ bpCompChoices r ρ n D dir τ.2.1.1 (fun i ↦ (τ.2.2.1 i).1) pA.1 (fun i ↦ (pB i).1),
          (bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
            (fun i ↦ (τ.2.2.2 i).1) W).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
  rfl

theorem bpTypeCount_nonneg (r ρ n D ℓ : ℕ) (dir : Bool)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ)
    (τ : BpConfigType (bootstrapMHat r)) (ξ₀ : Set (ℤ × ℤ)) :
    0 ≤ bpTypeCount r ρ n D ℓ dir h τ ξ₀ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma indicator_bpTypeCount_eq (r ρ n D ℓ : ℕ) (dir : Bool)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ)
    (τ : BpConfigType (bootstrapMHat r)) (Fh : Set (Set (ℤ × ℤ))) :
    let st := h (Fin.last ℓ)
    let stp := if hℓ1 : 1 ≤ ℓ then h ⟨ℓ - 1, by omega⟩ else (∅, ∅)
    let mainP := bpLinePool n (bpRowDiam D ρ) τ.1.1.1 (τ.1.2 && decide (1 ≤ ℓ))
      (bpMainLines dir st) (bpMainLines dir stp)
    let perpP := fun i : Fin τ.2.1.1 ↦
      bpLinePool n (bpColDiam r ρ) (τ.2.2.2 i).1 ((!τ.1.2) && decide (1 ≤ ℓ))
        (bpPerpLines dir st) (bpPerpLines dir stp)
    Fh.indicator (bpTypeCount r ρ n D ℓ dir h τ) = fun ξ₀ ↦
      ∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
        ∑ W ∈ bpCompChoices r ρ n D dir τ.2.1.1 (fun i ↦ (τ.2.2.1 i).1) pA.1 (fun i ↦ (pB i).1),
          (bpTrigEvent r ρ n τ.1.1.1 st (fun i ↦ (τ.2.2.1 i).1)
            (fun i ↦ (τ.2.2.2 i).1) W ∩ Fh).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ := by
  ext ξ₀
  by_cases hξ : ξ₀ ∈ Fh
  · simp only [Set.indicator_of_mem hξ, bpTypeCount]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases hW : ξ₀ ∈ bpTrigEvent r ρ n τ.1.1.1 (h (Fin.last ℓ)) (fun i ↦ (τ.2.2.1 i).1)
        (fun i ↦ (τ.2.2.2 i).1) W
    · rw [Set.indicator_of_mem hW, Set.indicator_of_mem (Set.mem_inter hW hξ)]
    · rw [Set.indicator_of_notMem hW,
        Set.indicator_of_notMem (s := bpTrigEvent r ρ n τ.1.1.1 (h (Fin.last ℓ))
          (fun i ↦ (τ.2.2.1 i).1) (fun i ↦ (τ.2.2.2 i).1) W ∩ Fh) (fun hc ↦ hW hc.1)]
  · simp only [Set.indicator_of_notMem hξ]; symm
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun W _ ↦
        Set.indicator_of_notMem (s := bpTrigEvent r ρ n τ.1.1.1 (h (Fin.last ℓ))
          (fun i ↦ (τ.2.2.1 i).1) (fun i ↦ (τ.2.2.2 i).1) W ∩ Fh) (fun hc ↦ hξ hc.2) _

theorem integrable_indicator_bpTypeCount (r ρ n D ℓ : ℕ) (dir : Bool)
    (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ)
    (τ : BpConfigType (bootstrapMHat r)) (p : unitInterval) :
    let Fh := {ξ₀ : Set (ℤ × ℤ) | bpCompHistory r ρ n ξ₀ ℓ = h}
    Integrable (Fh.indicator (bpTypeCount r ρ n D ℓ dir h τ))
      (setBer((Set.univ : Set (ℤ × ℤ)), p)) := by
  intro Fh
  rw [indicator_bpTypeCount_eq]
  have hmF : MeasurableSet Fh := measurableSet_bpCompHistory_eq r ρ n ℓ h
  exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦
      (integrable_const (1 : ℝ)).indicator ((measurableSet_bpTrigEvent ..).inter hmF)

/-- Deterministic per-configuration constant upper-bounding witness choices and subsets. -/
noncomputable def bpPerTypeConst (r ρ D : ℕ) : ℝ :=
  ((bpBoxCardBound r ρ D : ℝ) ^ (bootstrapMHat r + 1)) *
    ((2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ (bootstrapMHat r + 1)

theorem bpPerTypeConst_pos (r ρ D : ℕ) : 0 < bpPerTypeConst r ρ D := by
  have hb : (0 : ℝ) < (bpBoxCardBound r ρ D : ℝ) := by
    dsimp only [bpBoxCardBound]; positivity
  dsimp only [bpPerTypeConst]; positivity

/-- Expected value of `bpTypeCount` restricted to a good history `F_h`. -/
theorem integral_bpTypeCount_good_le {r ρ n D ℓ m : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hℓ : ℓ ≤ bootstrapMHat r) (dir : Bool)
    {h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ}
    {p : unitInterval} (hp : 0 < (p : ℝ)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hgood : IsGoodBpHistory r ρ n D ℓ p δ h)
    {τ : BpConfigType (bootstrapMHat r)} (hτ : bpValidType r ℓ m τ)
    {α : ℝ} (hα : α = bootstrapBeta r m ∨ (1 ≤ ℓ ∧ α = bootstrapBeta r (ℓ + 1))) :
    let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
    let Fh := {ξ₀ : Set (ℤ × ℤ) | bpCompHistory r ρ n ξ₀ ℓ = h}
    ∫ ξ₀, Fh.indicator (bpTypeCount r ρ n D ℓ dir h τ) ξ₀ ∂μ ≤
      bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real Fh := by
  intro μ Fh
  let a := τ.1.1.1
  let isNewMain := τ.1.2
  let q := τ.2.1.1
  let s : Fin q → ℕ := fun i ↦ (τ.2.2.1 i).1
  let b : Fin q → ℕ := fun i ↦ (τ.2.2.2 i).1
  have ha_le : a ≤ bootstrapMHat r := Nat.lt_succ_iff.mp τ.1.1.2
  have hq_le : q ≤ bootstrapMHat r + 1 := Nat.lt_succ_iff.mp τ.2.1.2
  have hb_le : ∀ i, b i ≤ bootstrapMHat r := fun i ↦ Nat.lt_succ_iff.mp (τ.2.2.2 i).2
  have hs_le : ∀ i, s i ≤ bootstrapMHat r + 1 := fun i ↦ Nat.lt_succ_iff.mp (τ.2.2.1 i).2
  rcases hτ with ⟨hq1, hs1, hm_ak, hak_le, hnew_true, hnew_false⟩
  let st := h (Fin.last ℓ)
  let stp := if hℓ1 : 1 ≤ ℓ then h ⟨ℓ - 1, by omega⟩ else (∅, ∅)
  let mainP := bpLinePool n (bpRowDiam D ρ) a (isNewMain && decide (1 ≤ ℓ))
    (bpMainLines dir st) (bpMainLines dir stp)
  let perpP := fun i : Fin q ↦
    bpLinePool n (bpColDiam r ρ) (b i) ((!isNewMain) && decide (1 ≤ ℓ))
      (bpPerpLines dir st) (bpPerpLines dir stp)
  have hmF : MeasurableSet Fh := measurableSet_bpCompHistory_eq r ρ n ℓ h
  rw [indicator_bpTypeCount_eq]
  have hint_term : ∀ W,
      Integrable ((bpTrigEvent r ρ n a st s b W ∩ Fh).indicator (1 : Set (ℤ × ℤ) → ℝ)) μ :=
    fun W ↦ (integrable_const (1 : ℝ)).indicator ((measurableSet_bpTrigEvent ..).inter hmF)
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun W _ ↦ hint_term W]
  have hsum_eq : (∑ pA ∈ mainP, ∫ ξ₀, (∑ pB ∈ Fintype.piFinset perpP,
      ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
        (bpTrigEvent r ρ n a st s b W ∩ Fh).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀) ∂μ) =
      ∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
        ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
          μ.real (bpTrigEvent r ρ n a st s b W ∩ Fh) := by
    refine Finset.sum_congr rfl fun pA _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun W _ ↦ hint_term W]
    refine Finset.sum_congr rfl fun pB _ ↦ ?_
    rw [integral_finsetSum _ fun W _ ↦ hint_term W]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    exact integral_indicator_one ((measurableSet_bpTrigEvent ..).inter hmF)
  rw [hsum_eq]
  let KU : ℝ := ((2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2))) ^ q
  let Usum : ℕ := ∑ i : Fin q, bpReqBlack r a (b i) (s i)
  have hinner : ∀ pA ∈ mainP, ∀ pB ∈ Fintype.piFinset perpP,
      ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
        μ.real (bpTrigEvent r ρ n a st s b W ∩ Fh) ≤
        ((bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i)) *
          (KU * (p : ℝ) ^ Usum * μ.real Fh) := fun pA _ pB _ ↦ by
    calc
      ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
          μ.real (bpTrigEvent r ρ n a st s b W ∩ Fh)
        ≤ ∑ _W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
            (KU * (p : ℝ) ^ Usum * μ.real Fh) :=
          Finset.sum_le_sum fun W hW ↦
            prob_bpTrigEvent_inter_history_le hn dir h hs_le hW p
      _ = (#(bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1)) : ℝ) *
            (KU * (p : ℝ) ^ Usum * μ.real Fh) := by simp [nsmul_eq_mul]
      _ ≤ ((bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i)) *
            (KU * (p : ℝ) ^ Usum * μ.real Fh) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_bpCompChoices_le r ρ n D dir q s pA.1 (fun i ↦ (pB i).1)
  have hsum_le : (∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
      ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
        μ.real (bpTrigEvent r ρ n a st s b W ∩ Fh)) ≤
      (#mainP : ℝ) * (∏ i : Fin q, (#(perpP i) : ℝ)) *
        ((bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i) * KU) *
        (p : ℝ) ^ Usum * μ.real Fh := by
    have h1 : (∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
        ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
          μ.real (bpTrigEvent r ρ n a st s b W ∩ Fh)) ≤
        ∑ _pA ∈ mainP, ∑ _pB ∈ Fintype.piFinset perpP,
          (((bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i)) *
            (KU * (p : ℝ) ^ Usum * μ.real Fh)) :=
      Finset.sum_le_sum fun pA hpA ↦ Finset.sum_le_sum fun pB hpB ↦ hinner pA hpA pB hpB
    have hcard_pi : (#(Fintype.piFinset perpP) : ℝ) = ∏ i : Fin q, (#(perpP i) : ℝ) := by
      rw [Fintype.card_piFinset]; push_cast; rfl
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_pi] at h1
    linarith
  have hconst_le : (bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i) * KU ≤
      bpPerTypeConst r ρ D := by
    have hbox1 : (1 : ℝ) ≤ (bpBoxCardBound r ρ D : ℝ) := by
      have : 1 ≤ bpBoxCardBound r ρ D := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact_mod_cast this
    have h2_1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((bootstrapMHat r + 1) * (4 * ρ + 2)) :=
      one_le_pow₀ (by norm_num)
    have hsum_s_le : ∑ i : Fin q, s i ≤ bootstrapMHat r + 1 := by
      change a + ∑ i : Fin q, s i ≤ bootstrapMHat r + 1 at hak_le; omega
    exact mul_le_mul (pow_le_pow_right₀ hbox1 hsum_s_le) (pow_le_pow_right₀ h2_1 hq_le)
      (by positivity) (by positivity)
  have hgood_n := hgood.2.2.1
  have hgood_L := hgood.2.2.2.1
  have hgood_D := hgood.2.2.2.2
  have hpool_old : ∀ (diam j : ℕ) (P : Finset ℤ),
      j ≤ bootstrapMHat r →
      (∀ S, S ∈ periodicClumpsIn n diam j P →
        S ∈ periodicClumpsIn n diam j st.1 ∨ S ∈ periodicClumpsIn n diam j st.2) →
      (1 ≤ j → ((#(periodicClumpsIn n diam j st.1) +
        #(periodicClumpsIn n diam j st.2) : ℕ) : ℝ) ≤ δ * (p : ℝ) ^ (-bootstrapBeta r j)) →
      (#(bpLinePool n diam j false P (bpMainLines dir stp)) : ℝ) ≤
        δ * (p : ℝ) ^ (-bootstrapBeta r j) := fun diam j P _ hsub hbd ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [bootstrapBeta_zero]
      exact (Nat.cast_le.mpr (card_bpLinePool_zero n diam false _ _)).trans hgood_n
    · have h1 := card_bpLinePool_pos (n := n) (diam := diam) hj false P (bpMainLines dir stp)
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have h2 : #(periodicClumpsIn n diam j P) ≤
          #(periodicClumpsIn n diam j st.1) + #(periodicClumpsIn n diam j st.2) :=
        (Finset.card_le_card (fun S hS ↦ Finset.mem_union.mpr (hsub S hS))).trans
          (Finset.card_union_le _ _)
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (hbd hj)
  have hmain_bound : (#mainP : ℝ) ≤
      δ * (p : ℝ) ^ (-(if isNewMain then bootstrapBeta r (max a ℓ) else bootstrapBeta r a)) := by
    cases his : isNewMain
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : mainP = bpLinePool n (bpRowDiam D ρ) a false (bpMainLines dir st)
          (bpMainLines dir stp) := by simp [mainP, his]
      rw [heq]
      refine hpool_old (bpRowDiam D ρ) a (bpMainLines dir st) ha_le
        (fun S hS ↦ by
          cases dir <;> simp only [bpMainLines, ↓reduceIte, Bool.false_eq_true] at hS ⊢ <;>
            [exact Or.inr hS; exact Or.inl hS])
        (fun ha1 ↦ (hgood_L a ha1 ha_le).1)
    · simp only [↓reduceIte]
      have ⟨hℓ1, ha1⟩ := hnew_true his
      have hle : #mainP ≤ #(periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir st) \
          periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir stp)) := by
        dsimp only [mainP]; rw [his, decide_eq_true hℓ1, Bool.true_and]
        simpa using card_bpLinePool_pos (n := n) (diam := bpRowDiam D ρ) ha1 true
          (bpMainLines dir st) (bpMainLines dir stp)
      have hstp_eq : stp = h ⟨ℓ - 1, by omega⟩ := by simp [stp, hℓ1]
      have hle_sum : #(periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir st) \
            periodicClumpsIn n (bpRowDiam D ρ) a (bpMainLines dir stp)) ≤
          #(periodicClumpsIn n (bpRowDiam D ρ) a st.1 \
              periodicClumpsIn n (bpRowDiam D ρ) a (h ⟨ℓ - 1, by omega⟩).1) +
            #(periodicClumpsIn n (bpRowDiam D ρ) a st.2 \
              periodicClumpsIn n (bpRowDiam D ρ) a (h ⟨ℓ - 1, by omega⟩).2) := by
        rw [hstp_eq]; cases dir <;> simp [bpMainLines]
      exact (Nat.cast_le.mpr (hle.trans hle_sum)).trans (hgood_D hℓ1 a ha1 ha_le).1
  have hperp_old : ∀ i : Fin q,
      (#(bpLinePool n (bpColDiam r ρ) (b i) false (bpPerpLines dir st)
        (bpPerpLines dir stp)) : ℝ) ≤ δ * (p : ℝ) ^ (-bootstrapBeta r (b i)) := fun i ↦ by
    have hEq : bpLinePool n (bpColDiam r ρ) (b i) false (bpPerpLines dir st)
        (bpPerpLines dir stp) = bpLinePool n (bpColDiam r ρ) (b i) false (bpPerpLines dir st)
          (bpMainLines dir stp) := by
      by_cases hb0 : b i = 0 <;> simp [bpLinePool, hb0]
    rw [hEq]
    refine hpool_old (bpColDiam r ρ) (b i) (bpPerpLines dir st) (hb_le i)
      (fun S hS ↦ by
        cases dir <;> simp only [bpPerpLines, ↓reduceIte, Bool.false_eq_true] at hS ⊢ <;>
          [exact Or.inl hS; exact Or.inr hS])
      (fun hb1 ↦ (hgood_L (b i) hb1 (hb_le i)).2)
  have hperp_bound : ∀ i : Fin q, (#(perpP i) : ℝ) ≤
      δ * (p : ℝ) ^ (-(if isNewMain then bootstrapBeta r (b i)
        else bootstrapBeta r (max (b i) ℓ))) := fun i ↦ by
    cases his : isNewMain
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ1
      · have hmax_eq : max (b i) ℓ = b i := by rw [hℓ0]; exact Nat.max_zero _
        rw [hmax_eq]
        have heq : perpP i = bpLinePool n (bpColDiam r ρ) (b i) false (bpPerpLines dir st)
            (bpPerpLines dir stp) := by simp [perpP, his, hℓ0]
        rw [heq]; exact hperp_old i
      · have hb1 := hnew_false his hℓ1 i
        have hle : #(perpP i) ≤ #(periodicClumpsIn n (bpColDiam r ρ) (b i) (bpPerpLines dir st) \
            periodicClumpsIn n (bpColDiam r ρ) (b i) (bpPerpLines dir stp)) := by
          dsimp only [perpP]; rw [his, decide_eq_true (Nat.succ_le_of_lt hℓ1)]
          simp only [Bool.not_false, Bool.true_and]
          simpa using card_bpLinePool_pos (n := n) (diam := bpColDiam r ρ) hb1 true
            (bpPerpLines dir st) (bpPerpLines dir stp)
        have hstp_eq : stp = h ⟨ℓ - 1, by omega⟩ := by simp [stp, Nat.succ_le_of_lt hℓ1]
        have hle_sum : #(periodicClumpsIn n (bpColDiam r ρ) (b i) (bpPerpLines dir st) \
              periodicClumpsIn n (bpColDiam r ρ) (b i) (bpPerpLines dir stp)) ≤
            #(periodicClumpsIn n (bpColDiam r ρ) (b i) st.1 \
                periodicClumpsIn n (bpColDiam r ρ) (b i) (h ⟨ℓ - 1, by omega⟩).1) +
              #(periodicClumpsIn n (bpColDiam r ρ) (b i) st.2 \
                periodicClumpsIn n (bpColDiam r ρ) (b i) (h ⟨ℓ - 1, by omega⟩).2) := by
          rw [hstp_eq]; cases dir <;> simp [bpPerpLines]
        exact (Nat.cast_le.mpr (hle.trans hle_sum)).trans (hgood_D hℓ1 (b i) hb1 (hb_le i)).2
    · simp only [↓reduceIte]
      have heq : perpP i = bpLinePool n (bpColDiam r ρ) (b i) false (bpPerpLines dir st)
          (bpPerpLines dir stp) := by simp [perpP, his]
      rw [heq]; exact hperp_old i
  let E : ℝ := (if isNewMain then bootstrapBeta r (max a ℓ) else bootstrapBeta r a) +
    ∑ i : Fin q, ((if isNewMain then bootstrapBeta r (b i)
      else bootstrapBeta r (max (b i) ℓ)) - (bpReqBlack r a (b i) (s i) : ℝ))
  have hE_le : E ≤ α := by
    have hk1 : 1 ≤ ∑ i : Fin q, s i := by
      obtain ⟨i₀⟩ : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (by omega)
      exact (hs1 i₀).trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j)) (Finset.mem_univ i₀))
    have hbeta_m : bootstrapBeta r (a + ∑ i : Fin q, s i) ≤ bootstrapBeta r m :=
      bootstrapBeta_antiOn (by omega) (Set.mem_Iic.mpr (by omega))
        (Set.mem_Iic.mpr hak_le) hm_ak
    cases his : isNewMain
    · have hc2 := config_exp_case2_le hr ha_le hℓ hq1 s b hs1 hb_le hak_le
      have hEeq : E = bootstrapBeta r a +
          ∑ i : Fin q, (bootstrapBeta r (max (b i) ℓ) - (bpReqBlack r a (b i) (s i) : ℝ)) := by
        simp [E, his]
      rw [hEeq]
      rcases hα with rfl | ⟨_, rfl⟩
      · exact hc2.1.trans hbeta_m
      · exact hc2.2
    · have hc1 := config_exp_case1_le hr ha_le hℓ s b hs1 hb_le hk1 hak_le
      have hEeq : E = bootstrapBeta r (max a ℓ) +
          ∑ i : Fin q, (bootstrapBeta r (b i) - (bpReqBlack r a (b i) (s i) : ℝ)) := by
        simp [E, his]
      rw [hEeq]
      rcases hα with rfl | ⟨_, rfl⟩
      · exact hc1.1.trans hbeta_m
      · exact hc1.2
  let βm : ℝ := if isNewMain then bootstrapBeta r (max a ℓ) else bootstrapBeta r a
  let βp : Fin q → ℝ := fun i ↦
    if isNewMain then bootstrapBeta r (b i) else bootstrapBeta r (max (b i) ℓ)
  have hprod_bound : (#mainP : ℝ) * (∏ i : Fin q, (#(perpP i) : ℝ)) * (p : ℝ) ^ Usum ≤
      δ * (p : ℝ) ^ (-α) := by
    have hprod_perp : ∏ i : Fin q, (#(perpP i) : ℝ) ≤
        δ ^ q * (p : ℝ) ^ (-(∑ i : Fin q, βp i)) := by
      calc
        ∏ i : Fin q, (#(perpP i) : ℝ)
          ≤ ∏ i : Fin q, (δ * (p : ℝ) ^ (-βp i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hperp_bound i
        _ = (∏ _i : Fin q, δ) * ∏ i : Fin q, (p : ℝ) ^ (-βp i) := Finset.prod_mul_distrib
        _ = δ ^ q * (p : ℝ) ^ (-(∑ i : Fin q, βp i)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hp,
              ← Finset.sum_neg_distrib]
    have hδ_pow : δ * δ ^ q ≤ δ := by
      have h1 : δ ^ q ≤ 1 := pow_le_one₀ hδ0.le hδ1
      nlinarith
    have hrpow_id : (p : ℝ) ^ (-βm) * (p : ℝ) ^ (-(∑ i : Fin q, βp i)) * (p : ℝ) ^ Usum =
        (p : ℝ) ^ (-E) := by
      rw [← Real.rpow_natCast (p : ℝ) Usum, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1; dsimp only [E, Usum, βm, βp]; rw [Nat.cast_sum, Finset.sum_sub_distrib]; ring
    have hrpow_le : (p : ℝ) ^ (-E) ≤ (p : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg hE_le)
    calc
      (#mainP : ℝ) * (∏ i : Fin q, (#(perpP i) : ℝ)) * (p : ℝ) ^ Usum
        ≤ (δ * (p : ℝ) ^ (-βm)) * (δ ^ q * (p : ℝ) ^ (-(∑ i : Fin q, βp i))) * (p : ℝ) ^ Usum :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hmain_bound hprod_perp (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              (by positivity)) (pow_nonneg hp.le _)
      _ = (δ * δ ^ q) * ((p : ℝ) ^ (-βm) * (p : ℝ) ^ (-(∑ i : Fin q, βp i)) * (p : ℝ) ^ Usum) := by
          ring
      _ = (δ * δ ^ q) * (p : ℝ) ^ (-E) := by rw [hrpow_id]
      _ ≤ δ * (p : ℝ) ^ (-α) :=
          mul_le_mul hδ_pow hrpow_le (Real.rpow_pos_of_pos hp _).le hδ0.le
  calc
    (∑ pA ∈ mainP, ∑ pB ∈ Fintype.piFinset perpP,
        ∑ W ∈ bpCompChoices r ρ n D dir q s pA.1 (fun i ↦ (pB i).1),
          μ.real (bpTrigEvent r ρ n a st s b W ∩ Fh))
      ≤ (#mainP : ℝ) * (∏ i : Fin q, (#(perpP i) : ℝ)) *
          ((bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i) * KU) *
          (p : ℝ) ^ Usum * μ.real Fh := hsum_le
    _ = ((bpBoxCardBound r ρ D : ℝ) ^ (∑ i : Fin q, s i) * KU) *
          ((#mainP : ℝ) * (∏ i : Fin q, (#(perpP i) : ℝ)) * (p : ℝ) ^ Usum) * μ.real Fh := by ring
    _ ≤ bpPerTypeConst r ρ D * (δ * (p : ℝ) ^ (-α)) * μ.real Fh := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        exact mul_le_mul hconst_le hprod_bound (by positivity) (bpPerTypeConst_pos r ρ D).le
    _ = bpPerTypeConst r ρ D * δ * (p : ℝ) ^ (-α) * μ.real Fh := by ring

end FixedHistoryFKG

end Papers.arxiv_2305_04378
