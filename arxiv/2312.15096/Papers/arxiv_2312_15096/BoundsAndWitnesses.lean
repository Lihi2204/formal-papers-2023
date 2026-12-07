module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Kostitsyna, Tim Ophelders, Irene
   Parada, Tom Peters, Willem Sonke, Bettina Speckmann, "Optimal In-Place Compaction of Sliding
   Cubes", arXiv:2312.15096, https://arxiv.org/abs/2312.15096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15096.LocalMoves
public import Papers.arxiv_2312_15096.PillarShove
public import Papers.arxiv_2312_15096.RefuteLemma12

import Mathlib.Tactic

/-!
# Worst-Case Compaction Lower Bound and Non-Vacuity Witnesses

This module formalizes the worst-case optimality lower bound of Section 3 (`main.tex:595-599`)
and records concrete, non-degenerate joint-hypothesis witnesses confirming non-vacuity for the
main positive theorems across the formalization.

## Main results

* `staircaseConfig`, `staircaseConfig_valid`, `staircaseConfig_card`,
  `staircaseConfig_coordSum`: the diagonal staircase path of `3 * w + 1` cubes tracing from
  `(0, 0, 0)` to `(w, w, w)` inside `[0, w]^3`.
* `lower_bound_compaction_moves`, `exists_lower_bound_config`: worst-case optimality lower bound
  (`main.tex:595-599`), proving that for every `w ≥ 16`, any move sequence compacting
  `staircaseConfig w` into a finished nonnegative configuration takes at least
  `(X_C + Y_C + Z_C) / 10` moves.
* `witness_lemma_moves_a_d_and_no_higher`, `witness_operations_a_to_d`, `witness_pillar_shove`,
  `witness_operationE_move`, `witness_lemma_common_non_cut`, `witness_high_component_theorems`,
  `witness_lemma_clear_low_component`, `witness_operationH_repaired_move`: concrete non-degenerate
  joint-hypothesis non-vacuity witnesses for the headline theorems.
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Worst-case optimality lower bound (`main.tex:595-599`) -/

/-- The `i`-th cube along the 3D staircase path tracing diagonally from `(0, 0, 0)` to `(w, w, w)`
inside `[0, w]^3` (`main.tex:596`). -/
def staircaseCoord (i : ℕ) : Coord :=
  let k : ℤ := (i / 3 : ℕ)
  match i % 3 with
  | 0 => (k, k, k)
  | 1 => (k + 1, k, k)
  | _ => (k + 1, k + 1, k)

/-- The diagonal staircase path configuration of `3 * w + 1` cubes in `[0, w]^3` (`main.tex:596`).
-/
def staircaseConfig (w : ℕ) : Finset Coord :=
  (Finset.range (3 * w + 1)).image staircaseCoord

/-- The coordinate sum of `staircaseCoord i` equals `i`. -/
theorem staircaseCoord_sum (i : ℕ) :
    (staircaseCoord i).1 + (staircaseCoord i).2.1 + (staircaseCoord i).2.2 = (i : ℤ) := by
  unfold staircaseCoord
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h] <;> omega

/-- `staircaseCoord` is injective. -/
theorem staircaseCoord_injective : Function.Injective staircaseCoord := by
  intro i j hij
  have hsum : (i : ℤ) = (j : ℤ) := by
    rw [← staircaseCoord_sum i, ← staircaseCoord_sum j, hij]
  exact_mod_cast hsum

/-- Minimum coordinate of `staircaseCoord i`. -/
theorem staircaseCoord_min (i : ℕ) :
    min (staircaseCoord i).1 (min (staircaseCoord i).2.1 (staircaseCoord i).2.2) =
      ((i / 3 : ℕ) : ℤ) := by
  unfold staircaseCoord
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h] <;> omega

/-- Every cube of `staircaseConfig w` lies in the bounding box `[0, w]^3`. -/
theorem staircaseCoord_bounds {w i : ℕ} (hi : i < 3 * w + 1) :
    0 ≤ (staircaseCoord i).1 ∧ (staircaseCoord i).1 ≤ (w : ℤ) ∧
    0 ≤ (staircaseCoord i).2.1 ∧ (staircaseCoord i).2.1 ≤ (w : ℤ) ∧
    0 ≤ (staircaseCoord i).2.2 ∧ (staircaseCoord i).2.2 ≤ (w : ℤ) := by
  unfold staircaseCoord
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h] <;> omega

/-- Consecutive cubes along `staircaseCoord` are grid-adjacent. -/
theorem staircaseCoord_adj (i : ℕ) :
    gridAdj (staircaseCoord i) (staircaseCoord (i + 1)) := by
  rw [gridAdj_iff]
  unfold staircaseCoord
  have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (i + 1) % 3 = 1 := by omega
    have h2 : (i + 1) / 3 = i / 3 := by omega
    simp only [h, h1, h2]
    norm_num
  · have h1 : (i + 1) % 3 = 2 := by omega
    have h2 : (i + 1) / 3 = i / 3 := by omega
    simp only [h, h1, h2]
    norm_num
  · have h1 : (i + 1) % 3 = 0 := by omega
    have h2 : (i + 1) / 3 = i / 3 + 1 := by omega
    simp only [h, h1, h2, Nat.cast_add, Nat.cast_one]
    norm_num

/-- `staircaseConfig w` has exactly `3 * w + 1` cubes. -/
theorem staircaseConfig_card (w : ℕ) : (staircaseConfig w).card = 3 * w + 1 := by
  unfold staircaseConfig
  rw [Finset.card_image_of_injective _ staircaseCoord_injective, Finset.card_range]

/-- For `1 ≤ w`, `staircaseConfig w` is a valid (connected, at least 2 cubes, nonnegative)
configuration containing `(0, 0, 0)` and `(w, w, w)` inside `[0, w]^3`. -/
theorem staircaseConfig_valid {w : ℕ} (hw : 1 ≤ w) :
    IsValidConfig (staircaseConfig w) ∧
    (0, 0, 0) ∈ staircaseConfig w ∧
    ((w : ℤ), (w : ℤ), (w : ℤ)) ∈ staircaseConfig w ∧
    (∀ c ∈ staircaseConfig w,
      0 ≤ c.1 ∧ c.1 ≤ (w : ℤ) ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ (w : ℤ) ∧
      0 ≤ c.2.2 ∧ c.2.2 ≤ (w : ℤ)) := by
  have hbox : ∀ c ∈ staircaseConfig w,
      0 ≤ c.1 ∧ c.1 ≤ (w : ℤ) ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ (w : ℤ) ∧
      0 ≤ c.2.2 ∧ c.2.2 ≤ (w : ℤ) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact staircaseCoord_bounds (Finset.mem_range.mp hi)
  have hnn : IsNonneg (staircaseConfig w) := by
    rw [isNonneg_iff]
    intro c hc
    obtain ⟨h1, _, h2, _, h3, _⟩ := hbox c hc
    exact ⟨h1, h2, h3⟩
  have hconn : IsConnected (staircaseConfig w) := by
    have heq : staircaseConfig w = ((List.range (3 * w + 1)).map staircaseCoord).toFinset := by
      ext c
      simp [staircaseConfig]
    rw [heq]
    refine isConnected_of_list_adj (by simp) fun i hi ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact staircaseCoord_adj i
  have hcard2 : 2 ≤ (staircaseConfig w).card := by
    rw [staircaseConfig_card]
    omega
  have h0 : (0, 0, 0) ∈ staircaseConfig w := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    rfl
  have hw_mem : ((w : ℤ), (w : ℤ), (w : ℤ)) ∈ staircaseConfig w := by
    refine Finset.mem_image.mpr ⟨3 * w, Finset.mem_range.mpr (by omega), ?_⟩
    unfold staircaseCoord
    have h1 : (3 * w) % 3 = 0 := by omega
    have h2 : (3 * w) / 3 = w := by omega
    simp only [h1, h2]
  exact ⟨isValidConfig_iff.mpr ⟨hconn, hcard2, hnn⟩, h0, hw_mem, hbox⟩

/-- Helper arithmetic identity `2 * ∑_{i=0}^n i = n * (n + 1)` over `ℤ`. -/
private theorem two_mul_sum_range_int (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), (i : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Exact sum of coordinates `X_C + Y_C + Z_C` of `staircaseConfig w`. -/
theorem staircaseConfig_coordSum (w : ℕ) :
    2 * (coordSumX (staircaseConfig w) + coordSumY (staircaseConfig w) +
      coordSumZ (staircaseConfig w)) = 9 * (w : ℤ) ^ 2 + 3 * (w : ℤ) := by
  rw [coordSumX_eq, coordSumY_eq, coordSumZ_eq,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold staircaseConfig
  rw [Finset.sum_image (fun a _ b _ h ↦ staircaseCoord_injective h)]
  simp_rw [staircaseCoord_sum]
  rw [two_mul_sum_range_int (3 * w)]
  push_cast
  ring

/-- Minimum coordinate of a cube `c = (x, y, z)`. -/
def minCoord (c : Coord) : ℤ :=
  min c.1 (min c.2.1 c.2.2)

/-- Sum of minimum coordinates across all cubes in `C`. -/
def minCoordSum (C : Finset Coord) : ℤ :=
  ∑ c ∈ C, minCoord c

/-- Exact value of `2 * minCoordSum (staircaseConfig w)`. -/
theorem staircaseConfig_minCoordSum (w : ℕ) :
    2 * minCoordSum (staircaseConfig w) = 3 * (w : ℤ) ^ 2 - (w : ℤ) := by
  unfold minCoordSum staircaseConfig
  rw [Finset.sum_image (fun a _ b _ h ↦ staircaseCoord_injective h)]
  simp_rw [minCoord, staircaseCoord_min]
  induction w with
  | zero => simp
  | succ k ih =>
    have hsplit : 3 * (k + 1) + 1 = ((3 * k + 1) + 1 + 1) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hd1 : (3 * k + 1) / 3 = k := by omega
    have hd2 : (3 * k + 1 + 1) / 3 = k := by omega
    have hd3 : (3 * k + 1 + 1 + 1) / 3 = k + 1 := by omega
    rw [hd1, hd2, hd3, mul_add, mul_add, mul_add, ih]
    push_cast
    ring

/-- Each valid sliding-cube move decreases `minCoordSum` by at most `1`. -/
theorem minCoordSum_applyMove_ge {C : Finset Coord} {c c' : Coord} (hm : IsMove C c c') :
    minCoordSum C - minCoordSum (applyMove C c c') ≤ 1 := by
  obtain ⟨hc, hc'⟩ := hm.mem_and_notMem
  obtain ⟨hx, hy, hz⟩ := hm.coord_diff_le_one
  have hnot : c' ∉ C.erase c := fun h ↦ hc' (Finset.mem_of_mem_erase h)
  have hsum_eq : minCoordSum (applyMove C c c') + minCoord c =
      minCoordSum C + minCoord c' := by
    unfold minCoordSum
    have happ : applyMove C c c' = insert c' (C.erase c) := by
      ext x
      simp [mem_applyMove]
    rw [happ, Finset.sum_insert hnot]
    have her := Finset.add_sum_erase C minCoord hc
    omega
  have hstep : minCoord c - minCoord c' ≤ 1 := by
    unfold minCoord
    have h1 : c.1 - c'.1 ≤ 1 := by linarith [(abs_le.mp hx).1]
    have h2 : c.2.1 - c'.2.1 ≤ 1 := by linarith [(abs_le.mp hy).1]
    have h3 : c.2.2 - c'.2.2 ≤ 1 := by linarith [(abs_le.mp hz).1]
    omega
  omega

/-- Over any `m`-move sequence, `minCoordSum` decreases by at most `m`. -/
theorem minCoordSum_moveSeq_le {m : ℕ} {C C' : Finset Coord} (hseq : IsMoveSeq m C C') :
    minCoordSum C - minCoordSum C' ≤ (m : ℤ) := by
  rw [isMoveSeq_iff] at hseq
  induction hseq with
  | refl _ => simp
  | step hm _ hnext _ ih =>
    have h1 := minCoordSum_applyMove_ge hm
    rw [hnext] at ih
    push_cast
    linarith

/-- In any finished nonnegative configuration `C'`, every cube `c ∈ C'` satisfies
`(minCoord c + 1)^3 ≤ C'.card` (`main.tex:597`). -/
theorem finished_minCoord_cube_le_card {C' : Finset Coord}
    (hfin : IsFinished C') (hnn : IsNonneg C') {c : Coord} (hc : c ∈ C') :
    (minCoord c + 1) ^ 3 ≤ (C'.card : ℤ) := by
  set a : ℤ := minCoord c
  have ha0 : 0 ≤ a := by
    obtain ⟨hx, hy, hz⟩ := hnn.mem hc
    dsimp [a, minCoord]
    omega
  have ha_le : a ≤ c.1 ∧ a ≤ c.2.1 ∧ a ≤ c.2.2 := by
    dsimp [a, minCoord]
    omega
  let I : Finset ℤ := Finset.Icc 0 a
  let box : Finset Coord := I ×ˢ (I ×ˢ I)
  have hsub : box ⊆ C' := by
    intro q hq
    simp only [box, I, Finset.mem_product, Finset.mem_Icc] at hq
    have hfc := (isFinished_iff.mp hfin) c hc
    exact (isFinishedCube_iff.mp hfc) q.1 q.2.1 q.2.2
      hq.1.1 (hq.1.2.trans ha_le.1)
      hq.2.1.1 (hq.2.1.2.trans ha_le.2.1)
      hq.2.2.1 (hq.2.2.2.trans ha_le.2.2)
  have hcard_le : box.card ≤ C'.card := Finset.card_le_card hsub
  have hIcard : (I.card : ℤ) = a + 1 := by
    simp only [I, Int.card_Icc]
    omega
  have hbox_card : box.card = I.card ^ 3 := by
    simp only [box, Finset.card_product]
    ring
  have hcast : ((I.card : ℤ) ^ 3) ≤ (C'.card : ℤ) := by
    exact_mod_cast hbox_card ▸ hcard_le
  rwa [hIcard] at hcast

/-- **Worst-Case Optimality Lower Bound** (`main.tex:595-599`): For every `w ≥ 16`, compacting
the diagonal staircase path `staircaseConfig w` of `3 * w + 1` cubes in `[0, w]^3` into any
finished nonnegative configuration requires at least `(X_C + Y_C + Z_C) / 10` valid moves. -/
theorem lower_bound_compaction_moves {w : ℕ} (hw : 16 ≤ w) {m : ℕ} {C' : Finset Coord}
    (hseq : IsMoveSeq m (staircaseConfig w) C') (hnn' : IsNonneg C') (hfin' : IsFinished C') :
    coordSumX (staircaseConfig w) + coordSumY (staircaseConfig w) +
      coordSumZ (staircaseConfig w) ≤ 10 * (m : ℤ) := by
  have hcard' : C'.card = 3 * w + 1 := by
    rw [(isMoveSeq_iff.mp hseq).card_eq, staircaseConfig_card]
  have hmin_bound : ∀ c ∈ C', 4 * minCoord c ≤ (w : ℤ) := by
    intro c hc
    have hcube := finished_minCoord_cube_le_card hfin' hnn' hc
    rw [hcard'] at hcube
    set q : ℤ := (w : ℤ) / 4
    have hq4 : 4 ≤ q := by omega
    have hw_le : (w : ℤ) ≤ 4 * q + 3 := by omega
    have hlt : minCoord c < q := by
      by_contra hge
      push Not at hge
      have hmono : (q + 1) ^ 3 ≤ (minCoord c + 1) ^ 3 :=
        pow_le_pow_left₀ (by omega) (by omega) 3
      have hcontra : (q + 1) ^ 3 ≤ 12 * q + 10 := by
        have h3w : (3 * (w : ℤ) + 1) ≤ 12 * q + 10 := by omega
        have hcast' : ((3 * w + 1 : ℕ) : ℤ) = 3 * (w : ℤ) + 1 := by push_cast; ring
        rw [hcast'] at hcube
        linarith
      have hident : (q + 1) ^ 3 - (12 * q + 10) = (q - 4) * (q ^ 2 + 7 * q + 19) + 67 := by ring
      have hpos : 0 < (q - 4) * (q ^ 2 + 7 * q + 19) + 67 := by nlinarith
      linarith
    omega
  have hsum_fin : 4 * minCoordSum C' ≤ (3 * (w : ℤ) + 1) * (w : ℤ) := by
    unfold minCoordSum
    rw [Finset.mul_sum]
    calc
      ∑ c ∈ C', 4 * minCoord c ≤ ∑ _c ∈ C', (w : ℤ) :=
        Finset.sum_le_sum fun c hc ↦ hmin_bound c hc
      _ = (C'.card : ℤ) * (w : ℤ) := by simp
      _ = (3 * (w : ℤ) + 1) * (w : ℤ) := by rw [hcard']; push_cast; ring
  have hdiff := minCoordSum_moveSeq_le hseq
  have hinit := staircaseConfig_minCoordSum w
  have hxyz := staircaseConfig_coordSum w
  have hwz : (16 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw
  nlinarith

/-- Arbitrarily large worst-case compaction lower bound family (`main.tex:595-599`): for every
`N : ℕ`, there exists a valid configuration `C` with `N ≤ C.card` such that every move sequence
reconfiguring `C` into a finished nonnegative configuration uses at least
`(X_C + Y_C + Z_C) / 10` moves. -/
theorem exists_lower_bound_config (N : ℕ) :
    ∃ C : Finset Coord, IsValidConfig C ∧ N ≤ C.card ∧
      ∀ (m : ℕ) (C' : Finset Coord),
        IsMoveSeq m C C' → IsNonneg C' → IsFinished C' →
        coordSumX C + coordSumY C + coordSumZ C ≤ 10 * (m : ℤ) := by
  let w := max 16 N
  refine ⟨staircaseConfig w, (staircaseConfig_valid (by omega)).1, ?_,
    fun m C' hseq hnn' hfin' ↦ ?_⟩
  · rw [staircaseConfig_card]; omega
  · exact lower_bound_compaction_moves (le_max_left 16 N) hseq hnn' hfin'

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Helper characterizing the cubes of a height-1 subpillar `⟨x, y, z, z⟩`. -/
private theorem subpillar_cubes_singleton (x y z : ℤ) :
    (Subpillar.mk x y z z le_rfl).cubes = {(x, y, z)} := by
  ext c
  simp only [Subpillar.mem_cubes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hz : c.2.2 = z := by omega
    exact Prod.ext h1 (Prod.ext h2 hz)
  · rintro rfl
    dsimp only
    exact ⟨rfl, rfl, le_rfl, le_rfl⟩

/-- Helper characterizing the cubes of a height-2 subpillar `⟨x, y, z, z + 1⟩`. -/
private theorem subpillar_cubes_pair (x y z : ℤ) :
    (Subpillar.mk x y z (z + 1) (by omega)).cubes = {(x, y, z), (x, y, z + 1)} := by
  ext c
  simp only [Subpillar.mem_cubes_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : c.2.2 = z ∨ c.2.2 = z + 1 := by omega
    rcases this with hz | hz
    · exact Or.inl (Prod.ext h1 (Prod.ext h2 hz))
    · exact Or.inr (Prod.ext h1 (Prod.ext h2 hz))
  · rintro (rfl | rfl)
    · dsimp only; exact ⟨rfl, rfl, le_rfl, by omega⟩
    · dsimp only; exact ⟨rfl, rfl, by omega, le_rfl⟩

/-- Helper characterizing the cubes of a height-3 subpillar `⟨x, y, 0, 2⟩`. -/
private theorem subpillar_cubes_triple (x y : ℤ) :
    (Subpillar.mk x y 0 2 (by omega)).cubes = {(x, y, 0), (x, y, 1), (x, y, 2)} := by
  ext c
  simp only [Subpillar.mem_cubes_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have : c.2.2 = 0 ∨ c.2.2 = 1 ∨ c.2.2 = 2 := by omega
    rcases this with hz | hz | hz
    · exact Or.inl (Prod.ext h1 (Prod.ext h2 hz))
    · exact Or.inr (Or.inl (Prod.ext h1 (Prod.ext h2 hz)))
    · exact Or.inr (Or.inr (Prod.ext h1 (Prod.ext h2 hz)))
  · rintro (rfl | rfl | rfl)
    · dsimp only; exact ⟨rfl, rfl, le_rfl, by omega⟩
    · dsimp only; exact ⟨rfl, rfl, by omega, by omega⟩
    · dsimp only; exact ⟨rfl, rfl, by omega, le_rfl⟩

/-- Joint-hypothesis witness for Lemma 1 (`lemma_moves_a_d`) and Lemma 2
(`lemma_no_higher_adj_pillar`) on a 4-cube two-pillar valid configuration. -/
theorem witness_lemma_moves_a_d_and_no_higher :
    ∃ (C : Finset Coord) (P P' : Subpillar),
      IsValidConfig C ∧ C.card = 4 ∧
      IsMaxSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      NoLocalAtoD C P ∧ NoLocalAtoE C P ∧
      IsSideAdjSubpillar C P P' := by
  let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1)}
  let P : Subpillar := ⟨0, 0, 0, 1, by omega⟩
  let P' : Subpillar := ⟨1, 0, 0, 1, by omega⟩
  have hPcubes : P.cubes = {(0, 0, 0), (0, 0, 1)} := subpillar_cubes_pair 0 0 0
  have hP'cubes : P'.cubes = {(1, 0, 0), (1, 0, 1)} := subpillar_cubes_pair 1 0 0
  have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
  have hconn : IsConnected C := by
    have heq : C = ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 0, 0)] : List Coord).toFinset := by
      decide
    rw [heq]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hP : IsMaxSubpillar C P := by
    rw [isPillar_iff, hPcubes]
    exact ⟨by decide, by decide, by decide⟩
  have hP' : IsMaxSubpillar C P' := by
    rw [isPillar_iff, hP'cubes]
    exact ⟨by decide, by decide, by decide⟩
  have hPnc : IsNonCutSet C P.cubes := by
    rw [isNonCutSet_iff, hPcubes]
    right
    have heq : C \ {(0, 0, 0), (0, 0, 1)} = ([(1, 0, 0), (1, 0, 1)] : List Coord).toFinset := by
      decide
    rw [heq]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hsideP' : IsSideAdjSubpillar C P P' := by
    rw [isSideAdjPillar_iff_overlap]
    refine ⟨hP', (isSide_iff _ _ _ _).mpr (by decide), by dsimp [P, P']; omega⟩
  have hside_eq : ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q = P' := by
    intro Q hQ
    obtain ⟨hQp, hside, _⟩ := isSideAdjPillar_iff.mp hQ
    obtain ⟨hQsub, hbelow, habove⟩ := isPillar_iff.mp hQp
    have hbot : (Q.x, Q.y, Q.zb) ∈ C := hQsub Q.bottom_mem_cubes
    have htop : (Q.x, Q.y, Q.zt) ∈ C := hQsub Q.top_mem_cubes
    have hQxy : Q.x = 1 ∧ Q.y = 0 := by
      rw [isSide_iff] at hside
      dsimp [P] at hside
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hbot
      rcases hbot with h | h | h | h
      all_goals
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun p : Coord ↦ p.2.1) h
        dsimp only at h1 h2
        first | exact ⟨h1, h2⟩ | (rw [h1, h2] at hside; norm_num at hside)
    have hQzb : Q.zb = 0 := by
      rw [hQxy.1, hQxy.2] at hbot hbelow
      have : Q.zb = 0 ∨ Q.zb = 1 := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hbot
        rcases hbot with h | h | h | h
        all_goals
          have h1 := congrArg Prod.fst h
          have h3 := congrArg (fun p : Coord ↦ p.2.2) h
          dsimp only at h1 h3
          omega
      rcases this with hz | hz
      · exact hz
      · exfalso; rw [hz] at hbelow; exact hbelow (by decide)
    have hQzt : Q.zt = 1 := by
      rw [hQxy.1, hQxy.2] at htop habove
      have : Q.zt = 0 ∨ Q.zt = 1 := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at htop
        rcases htop with h | h | h | h
        all_goals
          have h1 := congrArg Prod.fst h
          have h3 := congrArg (fun p : Coord ↦ p.2.2) h
          dsimp only at h1 h3
          omega
      rcases this with hz | hz
      · exfalso; rw [hz] at habove; exact habove (by decide)
      · exact hz
    exact Subpillar.ext hQxy.1 hQxy.2 hQzb hQzt
  have hnoAD : NoLocalAtoD C P := by
    rw [noLocalAtoD_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hA
      obtain ⟨Q, htop, hzt⟩ := appliesA_iff.mp hA
      have hQP' := hside_eq Q (isTopmostAdjPillar_iff.mp htop).1
      subst hQP'
      dsimp [P, P'] at hzt
      omega
    · intro hB
      obtain ⟨Q, hQ, hzb, _⟩ := appliesB_iff.mp hB
      have hQP' := hside_eq Q hQ
      subst hQP'
      dsimp [P, P'] at hzb
      omega
    · intro hC
      obtain ⟨_, Q, hQ, hzb⟩ := appliesC_iff.mp hC
      have hQP' := hside_eq Q hQ
      subst hQP'
      dsimp [P, P'] at hzb
      omega
    · intro hD
      obtain ⟨_, _, _, _, hpos⟩ := appliesD_iff.mp hD
      dsimp [P] at hpos
      omega
  have hnoAE : NoLocalAtoE C P := by
    refine noLocalAtoE_iff.mpr ⟨hnoAD, fun hE ↦ ?_⟩
    obtain ⟨_, Q, hQ, hzb, _⟩ := appliesE_iff.mp hE
    have hQP' := hside_eq Q hQ
    subst hQP'
    dsimp [P, P'] at hzb
    omega
  exact ⟨C, P, P', isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩,
    by decide, hP, hPnc, hnoAD, hnoAE, hsideP'⟩

/-- Joint-hypothesis witnesses for local Z-reduction operations (a), (b), (c), and (d)
(`operationA_move`, `operationB_move`, `operationC_move`, `operationD_move`). -/
theorem witness_operations_a_to_d :
    (∃ (C : Finset Coord) (P : Subpillar),
      IsValidConfig C ∧ IsSubpillar C P ∧ IsNonCutSet C P.cubes ∧ AppliesA C P) ∧
    (∃ (C : Finset Coord) (P : Subpillar),
      IsValidConfig C ∧ IsMaxSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      ¬ AppliesA C P ∧ AppliesB C P) ∧
    (∃ (C : Finset Coord) (P : Subpillar),
      IsValidConfig C ∧ IsMaxSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      ¬ AppliesA C P ∧ AppliesC C P) ∧
    (∃ (C : Finset Coord) (P : Subpillar),
      IsValidConfig C ∧ IsMaxSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      ¬ AppliesA C P ∧ AppliesD C P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Operation (a): 4 cubes, P = (0,0,0..2), P' = (1,0,0..0)
    let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 0, 0)}
    let P : Subpillar := ⟨0, 0, 0, 2, by omega⟩
    let P' : Subpillar := ⟨1, 0, 0, 0, le_rfl⟩
    have hPc : P.cubes = {(0, 0, 0), (0, 0, 1), (0, 0, 2)} := subpillar_cubes_triple 0 0
    have hP'c : P'.cubes = {(1, 0, 0)} := subpillar_cubes_singleton 1 0 0
    have hconn : IsConnected C := by
      have heq : C = ([(1, 0, 0), (0, 0, 0), (0, 0, 1), (0, 0, 2)] : List Coord).toFinset := by
        decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
    have hPsub : IsSubpillar C P := isSubpillar_iff.mpr (by rw [hPc]; decide)
    have hP'p : IsMaxSubpillar C P' := isPillar_iff.mpr ⟨by rw [hP'c]; decide, by decide, by decide⟩
    have hPnc : IsNonCutSet C P.cubes := by
      rw [isNonCutSet_iff, hPc]; right
      have heq : C \ {(0, 0, 0), (0, 0, 1), (0, 0, 2)} = ([(1, 0, 0)] : List Coord).toFinset := by
        decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have htopA : IsTopmostAdjSubpillar C P P' := by
      refine isTopmostAdjPillar_iff.mpr ⟨isSideAdjPillar_iff_overlap.mpr
        ⟨hP'p, (isSide_iff _ _ _ _).mpr (by decide), by dsimp [P, P']; omega⟩, ?_⟩
      intro Q hQ hQx hQy
      have htop : (Q.x, Q.y, Q.zt) ∈ C :=
        (isPillar_iff.mp (isSideAdjPillar_iff.mp hQ).1).1 Q.top_mem_cubes
      rw [hQx, hQy] at htop
      dsimp [P'] at htop ⊢
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at htop
      rcases htop with h | h | h | h
      all_goals
        have h1 := congrArg Prod.fst h
        have h3 := congrArg (fun p : Coord ↦ p.2.2) h
        dsimp only at h1 h3
        omega
    have hA : AppliesA C P := appliesA_iff.mpr ⟨P', htopA, by dsimp [P, P']; omega⟩
    exact ⟨C, P, isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩, hPsub, hPnc, hA⟩
  · -- Operation (b): 3 cubes, P = (0,0,0..1), P' = (1,0,1..1)
    let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (1, 0, 1)}
    let P : Subpillar := ⟨0, 0, 0, 1, by omega⟩
    let P' : Subpillar := ⟨1, 0, 1, 1, le_rfl⟩
    have hPc : P.cubes = {(0, 0, 0), (0, 0, 1)} := subpillar_cubes_pair 0 0 0
    have hP'c : P'.cubes = {(1, 0, 1)} := subpillar_cubes_singleton 1 0 1
    have hconn : IsConnected C := by
      have heq : C = ([(0, 0, 0), (0, 0, 1), (1, 0, 1)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
    have hPp : IsMaxSubpillar C P := isPillar_iff.mpr ⟨by rw [hPc]; decide, by decide, by decide⟩
    have hP'p : IsMaxSubpillar C P' := isPillar_iff.mpr ⟨by rw [hP'c]; decide, by decide, by decide⟩
    have hPnc : IsNonCutSet C P.cubes := by
      rw [isNonCutSet_iff, hPc]; right
      have heq : C \ {(0, 0, 0), (0, 0, 1)} = ([(1, 0, 1)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnotA : ¬ AppliesA C P := by
      intro hA
      obtain ⟨Q, htop, hzt⟩ := appliesA_iff.mp hA
      have hQtop : (Q.x, Q.y, Q.zt) ∈ C :=
        (isPillar_iff.mp (isSideAdjPillar_iff.mp (isTopmostAdjPillar_iff.mp htop).1).1).1
          Q.top_mem_cubes
      have hnnQ : 0 ≤ Q.zt := (by decide : ∀ c ∈ C, 0 ≤ c.2.2) _ hQtop
      dsimp [P] at hzt
      omega
    have hB : AppliesB C P := by
      refine appliesB_iff.mpr ⟨P', isSideAdjPillar_iff_overlap.mpr
        ⟨hP'p, (isSide_iff _ _ _ _).mpr (by decide), by dsimp [P, P']; omega⟩,
        by dsimp [P, P']; omega, ?_⟩
      rw [isNonCutCube_iff]
      right
      have heq : C.erase (P.x, P.y, P'.zb - 1) =
          ([(0, 0, 1), (1, 0, 1)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    exact ⟨C, P, isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩, hPp, hPnc, hnotA, hB⟩
  · -- Operation (c): 3 cubes, P = (1,0,1..1), P' = (0,0,0..1)
    let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (1, 0, 1)}
    let P : Subpillar := ⟨1, 0, 1, 1, le_rfl⟩
    let P' : Subpillar := ⟨0, 0, 0, 1, by omega⟩
    have hPc : P.cubes = {(1, 0, 1)} := subpillar_cubes_singleton 1 0 1
    have hP'c : P'.cubes = {(0, 0, 0), (0, 0, 1)} := subpillar_cubes_pair 0 0 0
    have hconn : IsConnected C := by
      have heq : C = ([(0, 0, 0), (0, 0, 1), (1, 0, 1)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
    have hPp : IsMaxSubpillar C P := isPillar_iff.mpr ⟨by rw [hPc]; decide, by decide, by decide⟩
    have hP'p : IsMaxSubpillar C P' := isPillar_iff.mpr ⟨by rw [hP'c]; decide, by decide, by decide⟩
    have hPnc : IsNonCutSet C P.cubes := by
      rw [isNonCutSet_iff, hPc]; right
      have heq : C \ {(1, 0, 1)} = ([(0, 0, 0), (0, 0, 1)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnotA : ¬ AppliesA C P := by
      intro hA
      obtain ⟨Q, htop, hzt⟩ := appliesA_iff.mp hA
      have hQtop : (Q.x, Q.y, Q.zt) ∈ C :=
        (isPillar_iff.mp (isSideAdjPillar_iff.mp (isTopmostAdjPillar_iff.mp htop).1).1).1
          Q.top_mem_cubes
      have hnnQ : 0 ≤ Q.zt := (by decide : ∀ c ∈ C, 0 ≤ c.2.2) _ hQtop
      dsimp [P] at hzt
      omega
    have hC : AppliesC C P :=
      appliesC_iff.mpr ⟨by decide, P', isSideAdjPillar_iff_overlap.mpr
        ⟨hP'p, (isSide_iff _ _ _ _).mpr (by decide), by dsimp [P, P']; omega⟩,
        by dsimp [P, P']; omega⟩
    exact ⟨C, P, isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩, hPp, hPnc, hnotA, hC⟩
  · -- Operation (d): 3 cubes, P = (0,0,1..1), P' = (1,0,1..2)
    let C : Finset Coord := {(0, 0, 1), (1, 0, 1), (1, 0, 2)}
    let P : Subpillar := ⟨0, 0, 1, 1, le_rfl⟩
    let P' : Subpillar := ⟨1, 0, 1, 2, by omega⟩
    have hPc : P.cubes = {(0, 0, 1)} := subpillar_cubes_singleton 0 0 1
    have hP'c : P'.cubes = {(1, 0, 1), (1, 0, 2)} := subpillar_cubes_pair 1 0 1
    have hconn : IsConnected C := by
      have heq : C = ([(0, 0, 1), (1, 0, 1), (1, 0, 2)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
    have hPp : IsMaxSubpillar C P := isPillar_iff.mpr ⟨by rw [hPc]; decide, by decide, by decide⟩
    have hP'p : IsMaxSubpillar C P' := isPillar_iff.mpr ⟨by rw [hP'c]; decide, by decide, by decide⟩
    have hPnc : IsNonCutSet C P.cubes := by
      rw [isNonCutSet_iff, hPc]; right
      have heq : C \ {(0, 0, 1)} = ([(1, 0, 1), (1, 0, 2)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have hnotA : ¬ AppliesA C P := by
      intro hA
      obtain ⟨Q, htop, hzt⟩ := appliesA_iff.mp hA
      have hQtop : (Q.x, Q.y, Q.zt) ∈ C :=
        (isPillar_iff.mp (isSideAdjPillar_iff.mp (isTopmostAdjPillar_iff.mp htop).1).1).1
          Q.top_mem_cubes
      have hnnQ : 0 ≤ Q.zt := (by decide : ∀ c ∈ C, 0 ≤ c.2.2) _ hQtop
      dsimp [P] at hzt
      omega
    have hbotP' : IsBottommostAdjSubpillar C P P' := by
      refine isBottommostAdjPillar_iff.mpr ⟨isSideAdjPillar_iff_overlap.mpr
        ⟨hP'p, (isSide_iff _ _ _ _).mpr (by decide), by dsimp [P, P']; omega⟩, ?_⟩
      intro Q hQ _ _
      have hbot : (Q.x, Q.y, Q.zb) ∈ C :=
        (isPillar_iff.mp (isSideAdjPillar_iff.mp hQ).1).1 Q.bottom_mem_cubes
      exact (by decide : ∀ c ∈ C, 1 ≤ c.2.2) _ hbot
    have hD : AppliesD C P :=
      appliesD_iff.mpr ⟨by decide, P', hbotP', by dsimp [P, P'], by dsimp [P]; omega⟩
    exact ⟨C, P, isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩, hPp, hPnc, hnotA, hD⟩

/-- Joint-hypothesis witness for the pillar-shove theorems (`pillar_shove_short_reachable` and
`pillar_shove_reachable`) on a 4-cube configuration with a height-3 pillar. -/
theorem witness_pillar_shove :
    ∃ (C : Finset Coord) (P : Subpillar) (x' y' x'' y'' : ℤ),
      IsValidConfig C ∧ C.card = 4 ∧
      IsSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      P.zb < P.zt ∧
      IsSide P.x P.y x' y' ∧ IsSide P.x P.y x'' y'' ∧ (x', y') ≠ (x'', y'') ∧
      (x', y', P.zt) ∈ C ∧
      (∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x', y', z) ∉ C) ∧
      (∀ z : ℤ, P.zb ≤ z → z ≤ P.zt - 1 → (x'', y'', z) ∉ C) := by
  let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 0, 2)}
  let P : Subpillar := ⟨0, 0, 0, 2, by omega⟩
  have hPc : P.cubes = {(0, 0, 0), (0, 0, 1), (0, 0, 2)} := subpillar_cubes_triple 0 0
  have hconn : IsConnected C := by
    have heq : C = ([(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 0, 2)] : List Coord).toFinset := by
      decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
  have hPnc : IsNonCutSet C P.cubes := by
    rw [isNonCutSet_iff, hPc]; right
    have heq : C \ {(0, 0, 0), (0, 0, 1), (0, 0, 2)} = ([(1, 0, 2)] : List Coord).toFinset := by
      decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  refine ⟨C, P, 1, 0, 0, 1, isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩,
    by decide, isSubpillar_iff.mpr (by rw [hPc]; decide), hPnc,
    by dsimp [P]; omega, (isSide_iff _ _ _ _).mpr (by decide),
    (isSide_iff _ _ _ _).mpr (by decide), by decide, by decide, ?_, ?_⟩
  · intro z hz1 hz2 hm
    have : z = 0 ∨ z = 1 := by dsimp [P] at hz1 hz2; omega
    rcases this with rfl | rfl
    · exact (by decide : (1, 0, 0) ∉ C) hm
    · exact (by decide : (1, 0, 1) ∉ C) hm
  · intro z hz1 hz2 hm
    have : z = 0 ∨ z = 1 := by dsimp [P] at hz1 hz2; omega
    rcases this with rfl | rfl
    · exact (by decide : (0, 1, 0) ∉ C) hm
    · exact (by decide : (0, 1, 1) ∉ C) hm

/-- Joint-hypothesis witness for Lemma 5 (`lemma_common_non_cut`) on a 4-cube configuration
containing a 3-pillar high component with a cut pillar. -/
theorem witness_lemma_common_non_cut :
    ∃ (C : Finset Coord) (H : HighComp C) (P : Subpillar)
      (_H' : (configGraph (highCompCubes C H \ P.cubes)).ConnectedComponent),
      IsValidConfig C ∧ C.card = 4 ∧
      IsMaxSubpillar (highCompCubes C H) P ∧
      ¬ IsNonCutSet (highCompCubes C H) P.cubes := by
  let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (1, 0, 1), (2, 0, 1)}
  let P : Subpillar := ⟨1, 0, 1, 1, le_rfl⟩
  have hPc : P.cubes = {(1, 0, 1)} := subpillar_cubes_singleton 1 0 1
  have hconn : IsConnected C := by
    have heq : C = ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (2, 0, 1)] : List Coord).toFinset := by
      decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
  have hhigh_eq : highCubes C = {(0, 0, 1), (1, 0, 1), (2, 0, 1)} := by
    ext c; simp only [mem_highCubes, C, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp_all
    · rintro (rfl | rfl | rfl) <;> refine ⟨by decide, by decide⟩
  have hhigh_conn : IsConnected (highCubes C) := by
    have heq : highCubes C = ([(0, 0, 1), (1, 0, 1), (2, 0, 1)] : List Coord).toFinset := by
      rw [hhigh_eq]; decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  have h001 : (0, 0, 1) ∈ highCubes C := by rw [hhigh_eq]; decide
  let H : HighComp C := (configGraph (highCubes C)).connectedComponentMk ⟨(0, 0, 1), h001⟩
  have hH_eq : highCompCubes C H = {(0, 0, 1), (1, 0, 1), (2, 0, 1)} := by
    rw [← hhigh_eq]
    ext c
    simp only [mem_highCompCubes_iff]
    constructor
    · rintro ⟨hc, _⟩; exact hc
    · intro hc
      refine ⟨hc, ?_⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (hhigh_conn.preconnected ⟨c, hc⟩ ⟨(0, 0, 1), h001⟩)
  have h001_sdiff : (0, 0, 1) ∈ highCompCubes C H \ P.cubes := by
    rw [hH_eq, hPc]; decide
  let H' : (configGraph (highCompCubes C H \ P.cubes)).ConnectedComponent :=
    (configGraph (highCompCubes C H \ P.cubes)).connectedComponentMk ⟨(0, 0, 1), h001_sdiff⟩
  have hPp : IsMaxSubpillar (highCompCubes C H) P := by
    rw [isPillar_iff, hH_eq, hPc]
    exact ⟨by decide, by decide, by decide⟩
  have hcut : ¬ IsNonCutSet (highCompCubes C H) P.cubes := by
    rw [isNonCutSet_iff, hH_eq, hPc]
    rintro (hemp | hconn')
    · exact (by decide : ({(0, 0, 1), (1, 0, 1), (2, 0, 1)} : Finset Coord) \ {(1, 0, 1)} ≠ ∅) hemp
    · refine not_isConnected_of_partition (A := {(0, 0, 1)}) (B := {(2, 0, 1)})
        (by decide) (by decide) (by decide) (by decide) ?_ hconn'
      rw [setsAdj_iff]
      rintro ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_singleton] at ha hb
      subst ha hb
      rw [gridAdj_iff] at hab
      norm_num at hab
  exact ⟨C, H, P, H', isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩, by decide, hPp, hcut⟩

/-- Joint-hypothesis witness for Lemma 3 (`lemma_single_pillar_component`), Corollary 4,
Lemma 6 (`lemma_high_component_pillar_non_cut`), Corollary 7, Lemma 8
(`lemma_high_component_finished`), and Corollary 9 on a 4-cube configuration. -/
theorem witness_high_component_theorems :
    ∃ (C : Finset Coord) (H : HighComp C) (P : Subpillar),
      IsValidConfig C ∧ C.card = 4 ∧
      ¬ AdmitsAtoE C ∧ ¬ AppliesF C ∧
      highCompCubes C H = P.cubes ∧
      IsMaxSubpillar (highCompCubes C H) P ∧
      IsConnected (C \ highCompCubes C H) := by
  let C : Finset Coord := {(0, 0, 0), (0, 0, 1), (1, 0, 0), (0, 1, 0)}
  let P : Subpillar := ⟨0, 0, 1, 1, le_rfl⟩
  have hPc : P.cubes = {(0, 0, 1)} := subpillar_cubes_singleton 0 0 1
  have hconn : IsConnected C := by
    have heq : C = ([(0, 0, 1), (0, 0, 0), (1, 0, 0), (0, 0, 0), (0, 1, 0)] : List Coord).toFinset
      := by decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
  have hhigh_eq : highCubes C = {(0, 0, 1)} := by
    ext c; simp only [mem_highCubes, C, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hz⟩ <;> simp_all
    · rintro rfl; exact ⟨by decide, by decide⟩
  have h001 : (0, 0, 1) ∈ highCubes C := by rw [hhigh_eq]; decide
  let H : HighComp C := (configGraph (highCubes C)).connectedComponentMk ⟨(0, 0, 1), h001⟩
  have hH_eq : highCompCubes C H = {(0, 0, 1)} := by
    ext c; simp only [mem_highCompCubes_iff, hhigh_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; exact ⟨rfl, rfl⟩
  have hcompl_conn : IsConnected (C \ highCompCubes C H) := by
    have heq : C \ highCompCubes C H = ([(1, 0, 0), (0, 0, 0), (0, 1, 0)] : List Coord).toFinset
      := by rw [hH_eq]; decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hnoAE : ¬ AdmitsAtoE C := by
    rw [admitsAtoE_iff]
    rintro ⟨Q, hQsub, hQnc, hOp⟩
    have hside_ex : ∃ Q' : Subpillar, IsSideAdjSubpillar C Q Q' := by
      rcases hOp with hA | hB | hC | hD | hE
      · obtain ⟨Q', htop, _⟩ := appliesA_iff.mp hA
        exact ⟨Q', (isTopmostAdjPillar_iff.mp htop).1⟩
      · obtain ⟨Q', hQ', _⟩ := appliesB_iff.mp hB; exact ⟨Q', hQ'⟩
      · obtain ⟨_, Q', hQ', _⟩ := appliesC_iff.mp hC; exact ⟨Q', hQ'⟩
      · obtain ⟨_, Q', hbot, _⟩ := appliesD_iff.mp hD
        exact ⟨Q', (isBottommostAdjPillar_iff.mp hbot).1⟩
      · obtain ⟨_, Q', hQ', _⟩ := appliesE_iff.mp hE; exact ⟨Q', hQ'⟩
    have hbotC : (Q.x, Q.y, Q.zb) ∈ C := (isSubpillar_iff.mp hQsub) Q.bottom_mem_cubes
    have htopC : (Q.x, Q.y, Q.zt) ∈ C := (isSubpillar_iff.mp hQsub) Q.top_mem_cubes
    have hQzb0 : Q.zb = 0 → (Q.x, Q.y) ≠ (0, 0) := by
      intro hzb0 hxy0
      have hx0 : Q.x = 0 := congrArg Prod.fst hxy0
      have hy0 : Q.y = 0 := congrArg Prod.snd hxy0
      have hQle := Q.hle
      have h000Q : (0, 0, 0) ∈ Q.cubes := by
        rw [Subpillar.mem_cubes_iff]
        dsimp only
        exact ⟨hx0.symm, hy0.symm, by omega, by omega⟩
      have h100nQ : (1, 0, 0) ∉ Q.cubes := by
        intro hm
        rw [Subpillar.mem_cubes_iff] at hm
        have hx1 := hm.1
        dsimp only at hx1
        omega
      have h010nQ : (0, 1, 0) ∉ Q.cubes := by
        intro hm
        rw [Subpillar.mem_cubes_iff] at hm
        have hy1 := hm.2.1
        dsimp only at hy1
        omega
      have hsdiff_sub : C \ Q.cubes = {(1, 0, 0), (0, 1, 0)} ∨
          C \ Q.cubes = {(0, 0, 1), (1, 0, 0), (0, 1, 0)} := by
        by_cases h001Q : (0, 0, 1) ∈ Q.cubes
        · left; ext x
          simp only [Finset.mem_sdiff, C, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnQ⟩
            · exact (hnQ h000Q).elim
            · exact (hnQ h001Q).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨by decide, h100nQ⟩
            · exact ⟨by decide, h010nQ⟩
        · right; ext x
          simp only [Finset.mem_sdiff, C, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnQ⟩
            · exact (hnQ h000Q).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨by decide, h001Q⟩
            · exact ⟨by decide, h100nQ⟩
            · exact ⟨by decide, h010nQ⟩
      rcases isNonCutSet_iff.mp hQnc with hemp | hconnQ
      · rcases hsdiff_sub with h | h
        · rw [h] at hemp; exact (by decide : ({(1, 0, 0), (0, 1, 0)} : Finset Coord) ≠ ∅) hemp
        · rw [h] at hemp
          exact (by decide : ({(0, 0, 1), (1, 0, 0), (0, 1, 0)} : Finset Coord) ≠ ∅) hemp
      · rcases hsdiff_sub with h | h
        · rw [h] at hconnQ
          refine not_isConnected_of_partition (A := {(1, 0, 0)}) (B := {(0, 1, 0)})
            (by decide) (by decide) (by decide) (by decide) ?_ hconnQ
          rw [setsAdj_iff]; rintro ⟨a, ha, b, hb, hab⟩
          rw [Finset.mem_singleton] at ha hb; subst ha hb
          rw [gridAdj_iff] at hab; norm_num at hab
        · rw [h] at hconnQ
          refine not_isConnected_of_partition (A := {(0, 0, 1)}) (B := {(1, 0, 0), (0, 1, 0)})
            (by decide) (by decide) (by decide) (by decide) ?_ hconnQ
          rw [setsAdj_iff]; rintro ⟨a, ha, b, hb, hab⟩
          rw [Finset.mem_singleton] at ha; subst ha
          rw [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> rw [gridAdj_iff] at hab <;> norm_num at hab
    by_cases hQzb : Q.zb = 0
    · -- `Q` is `(1, 0, 0..0)` or `(0, 1, 0..0)`; its only adjacent pillar has `zb = 0`, `zt = 1`.
      have hQzt0 : Q.zt = 0 := by
        have hne00 := hQzb0 hQzb
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at htopC
        rcases htopC with h | h | h | h
        all_goals
          have h1 := congrArg Prod.fst h
          have h2 := congrArg (fun p : Coord ↦ p.2.1) h
          have h3 := congrArg (fun p : Coord ↦ p.2.2) h
          dsimp only at h1 h2 h3
          first | omega | exact (hne00 (Prod.ext h1 h2)).elim
      have hQ'_zb0 : ∀ Q' : Subpillar, IsSideAdjSubpillar C Q Q' → Q'.zb = 0 ∧ 0 ≤ Q'.zt := by
        intro Q' hQ'
        obtain ⟨hQ'p, _, hov⟩ := isSideAdjPillar_iff_overlap.mp hQ'
        have hbot' : (Q'.x, Q'.y, Q'.zb) ∈ C := (isPillar_iff.mp hQ'p).1 Q'.bottom_mem_cubes
        have hnn' : 0 ≤ Q'.zb := (by decide : ∀ c ∈ C, 0 ≤ c.2.2) _ hbot'
        have hQ'le := Q'.hle
        have hle : Q'.zb ≤ Q.zt := le_trans (le_max_right _ _) (hov.trans (min_le_left _ _))
        exact ⟨by omega, by omega⟩
      rcases hOp with hA | hB | hC | hD | hE
      · obtain ⟨Q', htop, hzt⟩ := appliesA_iff.mp hA
        have := (hQ'_zb0 Q' (isTopmostAdjPillar_iff.mp htop).1).2; omega
      · obtain ⟨Q', hQ', hzb, _⟩ := appliesB_iff.mp hB
        have := (hQ'_zb0 Q' hQ').1; omega
      · obtain ⟨_, Q', hQ', hzb⟩ := appliesC_iff.mp hC
        have := (hQ'_zb0 Q' hQ').1; omega
      · obtain ⟨_, _, _, _, hpos⟩ := appliesD_iff.mp hD; omega
      · obtain ⟨_, Q', hQ', hzb, _⟩ := appliesE_iff.mp hE
        have := (hQ'_zb0 Q' hQ').1; omega
    · -- `Q.zb ≠ 0` forces `Q = (0, 0, 1..1)`, which has no side-adjacent pillar.
      have hQle := Q.hle
      have hQ001 : Q.x = 0 ∧ Q.y = 0 ∧ Q.zb = 1 ∧ Q.zt = 1 := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hbotC htopC
        rcases hbotC with h | h | h | h
        · have h3 := congrArg (fun p : Coord ↦ p.2.2) h; dsimp only at h3; omega
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg (fun p : Coord ↦ p.2.1) h
          have h3 := congrArg (fun p : Coord ↦ p.2.2) h
          dsimp only at h1 h2 h3
          rcases htopC with ht | ht | ht | ht
          all_goals
            have ht3 := congrArg (fun p : Coord ↦ p.2.2) ht
            dsimp only at ht3
            omega
        · have h3 := congrArg (fun p : Coord ↦ p.2.2) h; dsimp only at h3; omega
        · have h3 := congrArg (fun p : Coord ↦ p.2.2) h; dsimp only at h3; omega
      obtain ⟨hQx, hQy, hQzb1, hQzt1⟩ := hQ001
      obtain ⟨Q', hQ'⟩ := hside_ex
      obtain ⟨hQ'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hQ'
      have h1mem : (Q'.x, Q'.y, 1) ∈ Q'.cubes := by
        rw [Subpillar.mem_cubes_iff]
        dsimp only
        exact ⟨rfl, rfl, by omega, by omega⟩
      have h1in : (Q'.x, Q'.y, 1) ∈ C := (isPillar_iff.mp hQ'p).1 h1mem
      rw [isSide_iff] at hside
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at h1in
      rcases h1in with h | h | h | h
      all_goals
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun p : Coord ↦ p.2.1) h
        have h3 := congrArg (fun p : Coord ↦ p.2.2) h
        dsimp only at h1 h2 h3
        first | omega | (rw [hQx, hQy, h1, h2] at hside; norm_num at hside)
  have hnoF : ¬ AppliesF C := by
    rw [appliesF_iff, appliesFWith_iff]
    rintro ⟨c, hc, c', hm, hnn', hlt⟩
    rw [hhigh_eq, Finset.mem_singleton] at hc
    subst hc
    obtain ⟨hcC, hc'nC⟩ := hm.mem_and_notMem
    have hpot := configPotential_applyMove hcC hc'nC
    have hcp_lt : cubePotential c' < cubePotential (0, 0, 1) := by omega
    have hcp001 : cubePotential (0, 0, 1) = 16 := by
      rw [cubePotential_eq, cubeWeight_eval]; norm_num
    obtain ⟨hx0, hy0, hz0⟩ := hnn'.mem (mem_applyMove.mpr (Or.inl rfl))
    have hz_eq0 : c'.2.2 = 0 := by
      by_contra hne
      have hge1 : 1 ≤ c'.2.2 := by omega
      have hw4 : 4 ≤ cubeWeight c' := by
        have := cubeWeight_eval c'.1 c'.2.1 c'.2.2
        have heq : c' = (c'.1, c'.2.1, c'.2.2) := rfl
        rw [heq, this]; split_ifs <;> omega
      rw [cubePotential_eq] at hcp_lt
      nlinarith
    obtain ⟨hdx, hdy, _⟩ := hm.coord_diff_le_one
    dsimp only at hdx hdy
    have hx1 : c'.1 = 0 ∨ c'.1 = 1 := by
      have := abs_le.mp hdx; omega
    have hy1 : c'.2.1 = 0 ∨ c'.2.1 = 1 := by
      have := abs_le.mp hdy; omega
    have hc'eq : c' = (1, 1, 0) := by
      rcases hx1 with hx | hx <;> rcases hy1 with hy | hy
      · exfalso; have h0 : c' = (0, 0, 0) := Prod.ext hx (Prod.ext hy hz_eq0)
        exact hc'nC (h0 ▸ by decide)
      · exfalso; have h0 : c' = (0, 1, 0) := Prod.ext hx (Prod.ext hy hz_eq0)
        exact hc'nC (h0 ▸ by decide)
      · exfalso; have h0 : c' = (1, 0, 0) := Prod.ext hx (Prod.ext hy hz_eq0)
        exact hc'nC (h0 ▸ by decide)
      · exact Prod.ext hx (Prod.ext hy hz_eq0)
    subst hc'eq
    rcases (isMove_iff.mp hm).1 with hslide | hconv
    · obtain ⟨_, _, _, _, hcyc, _, _⟩ := isSlide_iff.mp hslide
      have hadj := ((isFourCycle_iff _ _ _ _).mp hcyc).2.2.1
      rw [gridAdj_iff] at hadj
      norm_num at hadj
    · obtain ⟨_, _, a, _, hcyc, _, _⟩ := isConvexTransition_iff.mp hconv
      have h1 := ((isFourCycle_iff _ _ _ _).mp hcyc).2.2.1
      have h2 := ((isFourCycle_iff _ _ _ _).mp hcyc).2.2.2.1
      rw [gridAdj_iff] at h1 h2
      norm_num at h1 h2
      have t1 : 1 ≤ |a.1| + |a.1 - 1| := by
        have h := abs_add_le ((0 : ℤ) - a.1) (a.1 - 1)
        rw [show (0 : ℤ) - a.1 + (a.1 - 1) = -1 by ring] at h
        norm_num at h
        exact h
      have t2 : 1 ≤ |a.2.1| + |a.2.1 - 1| := by
        have h := abs_add_le ((0 : ℤ) - a.2.1) (a.2.1 - 1)
        rw [show (0 : ℤ) - a.2.1 + (a.2.1 - 1) = -1 by ring] at h
        norm_num at h
        exact h
      have t3 : 1 ≤ |1 - a.2.2| + |a.2.2| := by
        have h := abs_add_le ((1 : ℤ) - a.2.2) (a.2.2 - 0)
        rw [show (1 : ℤ) - a.2.2 + (a.2.2 - 0) = 1 by ring] at h
        norm_num at h
        exact h
      linarith
  have hPp : IsMaxSubpillar (highCompCubes C H) P := by
    rw [isPillar_iff, hH_eq, hPc]
    exact ⟨by decide, by decide, by decide⟩
  exact ⟨C, H, P, isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩,
    by decide, hnoAE, hnoF, by rw [hH_eq, hPc], hPp, hcompl_conn⟩

/-- Joint-hypothesis witness for Lemma 10 (`lemma_clear_low_component` and
`exists_clear_low_of_two_le_maxDist`) on the 12-cube configuration `counterexample12`. -/
theorem witness_lemma_clear_low_component :
    ∃ (C : Finset Coord) (R : LowComp C),
      IsValidConfig C ∧ C.card = 12 ∧
      ¬ AdmitsAtoE C ∧ ¬ AppliesF C ∧
      IsRoot C R ∧
      ∃ v : LowHighVertex C, 2 ≤ (lowHighGraph C).dist (.inl R) v := by
  obtain ⟨hval, _, hnoAE, hnoF, R, L, _, hR, _, hdist, _⟩ := disproof_lemma_pillar_surrounded
  exact ⟨counterexample12, R, hval, counterexample12_card, hnoAE,
    mt appliesF_iff.mp (hnoF configPotential), hR, .inl L, by omega⟩

/-- Joint-hypothesis witness for the repaired operation (h) (`operationH_repaired_move`) and
height-1 clearing-pillar obstruction (`height_one_clearing_pillar_neighborhood_nonempty`) on the
7-cube configuration `opHCounterexample`. -/
theorem witness_operationH_repaired_move :
    ∃ (C : Finset Coord) (R L : LowComp C) (P : Subpillar),
      IsValidConfig C ∧ C.card = 7 ∧ (0, 0, 0) ∈ C ∧
      IsRoot C R ∧ IsClearLow C R L ∧ IsClearingSubpillar C L P ∧
      P.zb = 1 ∧ P.zt = 1 ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∈ C) ∧
      (P.x, P.y, 0) ∈ lowCompCubes C L ∧
      IsConnected (C.erase (P.x, P.y, 0)) := by
  obtain ⟨hval, R, L, hR, hclear, hP, h200L, hallN⟩ := opHCounterexample_clear_low_props
  obtain ⟨hcard, h000, hnc⟩ := opHCounterexample_card_origin_erase
  exact ⟨opHCounterexample, R, L, ⟨2, 0, 1, 1, le_rfl⟩, hval, hcard, h000,
    hR, hclear, hP, rfl, rfl, hallN, h200L, hnc⟩

/-- Joint-hypothesis witness for `operationE_move` (`enum:pillar_f`, `main.tex:337-341`),
including a locked head `P.zt = P'.zb + 1` where unlocking precedes the pillar shove. -/
theorem witness_operationE_move :
    ∃ (C : Finset Coord) (P : Subpillar),
      IsValidConfig C ∧ IsSubpillar C P ∧ IsNonCutSet C P.cubes ∧
      ¬ AppliesA C P ∧ AppliesE C P := by
  let C : Finset Coord :=
    {(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (1, 0, 2),
     (0, 0, 1), (0, 0, 2), (0, 0, 3)}
  let P : Subpillar := ⟨0, 0, 1, 3, by decide⟩
  let P' : Subpillar := ⟨1, 0, 2, 2, le_rfl⟩
  have hconn : IsConnected C := by
    have hL : C = ([(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (1, 0, 2),
        (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 1)] : List Coord).toFinset := by decide
    rw [hL]; exact isConnected_of_list_decide (by decide) (by decide)
  have hval : IsValidConfig C :=
    isValidConfig_iff.mpr ⟨hconn, by decide, isNonneg_iff.mpr (by decide)⟩
  have hPsub : IsSubpillar C P := by
    rw [isSubpillar_iff]
    intro ⟨cx, cy, cz⟩ hc
    rw [Subpillar.mem_cubes_iff] at hc
    dsimp [P] at hc
    have : (cx, cy, cz) ∈ ([(0, 0, 1), (0, 0, 2), (0, 0, 3)] : List Coord) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
    exact (by decide : ∀ x ∈ ([(0, 0, 1), (0, 0, 2), (0, 0, 3)] : List Coord), x ∈ C) _ this
  have hPnc : IsNonCutSet C P.cubes := by
    rw [isNonCutSet_iff]; right
    have hPeq : P.cubes = ([(0, 0, 1), (0, 0, 2), (0, 0, 3)] : List Coord).toFinset := by
      ext ⟨cx, cy, cz⟩
      rw [Subpillar.mem_cubes_iff]
      simp only [P, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
    have hs : C \ P.cubes =
        ([(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (1, 0, 2)] :
          List Coord).toFinset := by
      rw [hPeq]; decide
    rw [hs]; exact isConnected_of_list_decide (by decide) (by decide)
  have hP'p : IsMaxSubpillar C P' := isPillar_iff.mpr ⟨by
    intro ⟨cx, cy, cz⟩ hc
    rw [Subpillar.mem_cubes_iff] at hc
    dsimp [P'] at hc
    have : (cx, cy, cz) = (1, 0, 2) := by ext <;> dsimp <;> omega
    rw [this]; decide, by decide, by decide⟩
  have hside1 : IsSide P.x P.y P'.x P'.y := by rw [isSide_iff]; dsimp [P, P']; norm_num
  have hP'adj : IsSideAdjSubpillar C P P' :=
    isSideAdjPillar_iff_overlap.mpr ⟨hP'p, hside1, by dsimp [P, P']; omega⟩
  have huniq : ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.x = 1 → Q.y = 0 → Q = P' := by
    intro Q hQ hQx hQy
    obtain ⟨hQp, _, hov⟩ := isSideAdjPillar_iff_overlap.mp hQ
    have hQmem := hQp.subset Q.bottom_mem_cubes
    have hQb : Q.zb = 2 := by
      have : ∀ c ∈ C, c.1 = 1 → c.2.1 = 0 → c.2.2 = 0 ∨ c.2.2 = 2 := by decide
      rcases this _ hQmem hQx hQy with h0 | h2
      · exfalso
        dsimp only at h0
        exact (by decide : (1, 0, 1) ∉ C) (hQp.subset ((Subpillar.mem_cubes_iff Q _).mpr
          ⟨hQx.symm, hQy.symm, by dsimp [P] at hov ⊢; omega, by dsimp [P] at hov ⊢; omega⟩))
      · exact h2
    have hQt : Q.zt = 2 := by
      by_contra hne
      have hgt : 2 < Q.zt := by omega
      exact (by decide : (1, 0, 3) ∉ C) (hQp.subset ((Subpillar.mem_cubes_iff Q _).mpr
        ⟨hQx.symm, hQy.symm, by dsimp; omega, hgt⟩))
    cases Q; dsimp [P'] at hQx hQy hQb hQt ⊢; congr
  have hQ_is_10 : ∀ Q : Subpillar, IsSideAdjSubpillar C P Q → Q.x = 1 ∧ Q.y = 0 := by
    intro Q hQ
    obtain ⟨hQp, hsideQ, _⟩ := isSideAdjPillar_iff_overlap.mp hQ
    have hs := (isSide_iff _ _ _ _).mp hsideQ
    have hbox : ∀ c ∈ C, 0 ≤ c.1 ∧ c.2.1 = 0 := by decide
    have hmem := hbox _ (hQp.subset Q.bottom_mem_cubes)
    dsimp [P] at hs hmem ⊢
    rcases abs_cases (0 - Q.x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (0 - Q.y) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hnoA : ¬ AppliesA C P := by
    intro hA
    obtain ⟨Q, hQtop, hlt⟩ := appliesA_iff.mp hA
    obtain ⟨hQadj, _⟩ := isTopmostAdjPillar_iff.mp hQtop
    have hQside := hQ_is_10 Q hQadj
    have hQP' := huniq Q hQadj hQside.1 hQside.2
    subst hQP'
    dsimp [P, P'] at hlt; omega
  have hE : AppliesE C P := by
    rw [appliesE_iff]
    refine ⟨?_, P', hP'adj, by dsimp [P, P']; omega, ?_, 0, 1,
      by rw [isSide_iff]; dsimp [P]; norm_num,
      by intro h; simp only [Prod.mk.injEq] at h; dsimp [P'] at h; omega, ?_⟩
    · intro x' y' _ Q₁ Q₂ hQ₁ hQ₂ _ _ _ _
      have ha1 := hQ_is_10 Q₁ hQ₁
      have ha2 := hQ_is_10 Q₂ hQ₂
      exact (huniq Q₁ hQ₁ ha1.1 ha1.2).trans (huniq Q₂ hQ₂ ha2.1 ha2.2).symm
    · intro Q hQ _
      have h10 := hQ_is_10 Q hQ
      rw [huniq Q hQ h10.1 h10.2]
    · intro hm
      exact (by decide : ∀ c ∈ C, c.2.1 = 0) _ hm |> fun h ↦ by dsimp at h; omega
  exact ⟨C, P, hval, hPsub, hPnc, hnoA, hE⟩

end

end Papers.arxiv_2312_15096
