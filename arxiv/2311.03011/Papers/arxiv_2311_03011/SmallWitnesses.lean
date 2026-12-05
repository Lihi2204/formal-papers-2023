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

public import Papers.arxiv_2311_03011.FjordPolygons

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small Grid Witnesses, Exact Values at $n = 2$, and Proposition 1

Establishes the small-$n$ values and explicit full-grid polygon witnesses:
1. Exact extremal values `seqA 2 = 4` (`seqA_two`) and `seqA0 2 = 4` (`seqA0_two`).
2. Verified explicit simple grid polygons for `n = 3` (`s = 10`) and `n = 4` (`s = 36`), and
   verified explicit proper grid polygons for `n = 4` (`s = 20`) and `n = 6` (`s = 142`),
   checked via fast decidable boolean lattice-cycle validators.
3. Proposition 1 (`seqBeta_le_seqA`, `seqBeta_le_seqA_real`): `seqBeta n ≤ (seqA n : ℤ)` for all
   `n ≥ 2`, yielding `98 ≤ seqA 5` and `232 ≤ seqA 6`.

Standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2311_03011.seqA_two`, `seqA0_two`: exact values $a(2) = 4$ and $a_0(2) = 4$.
* `Papers.arxiv_2311_03011.witness3`, `polygon3`, `ten_le_seqA_three`: simple $3 \times 3$
  witness with squared sum $10$.
* `Papers.arxiv_2311_03011.witness4`, `polygon4`, `thirtySix_le_seqA_four`: simple $4 \times 4$
  witness with squared sum $36$.
* `Papers.arxiv_2311_03011.proper4`, `properPolygon4`, `twenty_le_seqA0_four`: proper
  $4 \times 4$ witness with squared sum $20$.
* `Papers.arxiv_2311_03011.proper6`, `properPolygon6`, `oneFourTwo_le_seqA0_six`: proper
  $6 \times 6$ witness with squared sum $142$.
* `Papers.arxiv_2311_03011.seqBeta_le_seqA`, `seqBeta_le_seqA_real`: lower bound
  $\beta(n) \le a(n)$ for all $n \ge 2$, with `ninetyEight_le_seqA_five` and
  `twoThreeTwo_le_seqA_six`.

## Source correspondence

* `full-grid.tex` Section 1 (`lines 112-163`), Table 1, Table 3,
  Figure `\ref{pirm-ast}`, Section 3.1 Proposition 1 (`\label{prop1}`, `lines 256-268`), and
  Section 4 Figure `a-nulis` (`lines 346-349`).

## Formalization Notes

None in the $n = 2$ values, verified witnesses ($n = 3, 4, 6$), or Proposition 1 for $n \ge 2$.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Exact extremal values at `n = 2` -/

private lemma gridFinset_two_eq :
    gridFinset 2 = ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (ℤ × ℤ)) := by
  ext ⟨x, y⟩
  simp only [mem_gridFinset_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma sum_gridFinset_two_fst : ∑ p ∈ gridFinset 2, p.1 = 6 := by
  rw [gridFinset_two_eq]
  norm_num

private lemma sum_gridFinset_two_snd : ∑ p ∈ gridFinset 2, p.2 = 6 := by
  rw [gridFinset_two_eq]
  norm_num

private lemma euclid2_ext_two {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext k
  fin_cases k
  · exact h0
  · exact h1

private lemma two_gridPolygon_edge_sq_le_one {L : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * 2)}
    (hL : IsGridPolygon 2 L) {v : Fin 4 → ℤ × ℤ} (hv_inj : Function.Injective v)
    (hv_mem : ∀ k : Fin 4, v k ∈ gridFinset 2) (hLv : L = gridPolygon v) (i : Fin 4) :
    ((v (finRotate 4 i)).1 - (v i).1).natAbs ^ 2 +
      ((v (finRotate 4 i)).2 - (v i).2).natAbs ^ 2 ≤ 1 := by
  have hi := mem_gridFinset_iff.mp (hv_mem i)
  have hj := mem_gridFinset_iff.mp (hv_mem (finRotate 4 i))
  have hdx01 : ((v (finRotate 4 i)).1 - (v i).1).natAbs = 0 ∨
      ((v (finRotate 4 i)).1 - (v i).1).natAbs = 1 := by omega
  have hdy01 : ((v (finRotate 4 i)).2 - (v i).2).natAbs = 0 ∨
      ((v (finRotate 4 i)).2 - (v i).2).natAbs = 1 := by omega
  rcases hdx01 with hdx0 | hdx1 <;> rcases hdy01 with hdy0 | hdy1
  · rw [hdx0, hdy0]; norm_num
  · rw [hdx0, hdy1]; norm_num
  · rw [hdx1, hdy0]; norm_num
  exfalso
  have hsum_i1 : (v i).1 + (v (finRotate 4 i)).1 = 3 := by omega
  have hsum_i2 : (v i).2 + (v (finRotate 4 i)).2 = 3 := by omega
  have himg : Finset.univ.image v = gridFinset 2 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
      exact hv_mem k
    · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin, card_gridFinset]
  have htot1 : ∑ k : Fin 4, (v k).1 = 6 := by
    rw [← Finset.sum_image (f := fun p : ℤ × ℤ ↦ p.1) (g := v) (fun _ _ _ _ h ↦ hv_inj h),
      himg, sum_gridFinset_two_fst]
  have htot2 : ∑ k : Fin 4, (v k).2 = 6 := by
    rw [← Finset.sum_image (f := fun p : ℤ × ℤ ↦ p.2) (g := v) (fun _ _ _ _ h ↦ hv_inj h),
      himg, sum_gridFinset_two_snd]
  have hsh1 : ∑ k : Fin 4, (v (i + k)).1 = 6 := by
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun k ↦ (v (i + k)).1) (fun k ↦ (v k).1)
      (fun _ ↦ rfl)]
    exact htot1
  have hsh2 : ∑ k : Fin 4, (v (i + k)).2 = 6 := by
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun k ↦ (v (i + k)).2) (fun k ↦ (v k).2)
      (fun _ ↦ rfl)]
    exact htot2
  rw [Fin.sum_univ_four] at hsh1 hsh2
  have hrot : ∀ k : Fin 4, finRotate 4 k = k + 1 := fun k ↦ by rw [finRotate_apply]
  have hi2_1 : (v (i + 2)).1 + (v (finRotate 4 (i + 2))).1 = 3 := by
    have hrot_i : finRotate 4 i = i + 1 := hrot i
    have hrot_i2 : finRotate 4 (i + 2) = i + 3 := by
      rw [hrot (i + 2), add_assoc]
      norm_num
    rw [hrot_i] at hsum_i1
    rw [hrot_i2]
    change (v (i + 2)).1 + (v (i + 3)).1 = 3
    have hi0 : i + 0 = i := add_zero i
    rw [hi0] at hsh1
    omega
  have hi2_2 : (v (i + 2)).2 + (v (finRotate 4 (i + 2))).2 = 3 := by
    have hrot_i : finRotate 4 i = i + 1 := hrot i
    have hrot_i2 : finRotate 4 (i + 2) = i + 3 := by
      rw [hrot (i + 2), add_assoc]
      norm_num
    rw [hrot_i] at hsum_i2
    rw [hrot_i2]
    change (v (i + 2)).2 + (v (i + 3)).2 = 3
    have hi0 : i + 0 = i := add_zero i
    rw [hi0] at hsh2
    omega
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 3 / 2]
  have hmid : ∀ k : Fin 4,
      (v k).1 + (v (finRotate 4 k)).1 = 3 → (v k).2 + (v (finRotate 4 k)).2 = 3 →
      m ∈ (gridPolygon v).edgeSet ℝ k := by
    intro k hk1 hk2
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, euclid2_ext_two ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply_module, gridPolygon_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, gridPoint_apply_zero, m]
      rw [hrot k] at hk1
      have hk1R : ((v k).1 : ℝ) + ((v (k + 1)).1 : ℝ) = 3 := by exact_mod_cast hk1
      norm_num
      linarith
    · simp only [AffineMap.lineMap_apply_module, gridPolygon_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, gridPoint_apply_one, m]
      rw [hrot k] at hk2
      have hk2R : ((v k).2 : ℝ) + ((v (k + 1)).2 : ℝ) = 3 := by exact_mod_cast hk2
      norm_num
      linarith
  have hm_i : m ∈ (gridPolygon v).edgeSet ℝ i := hmid i hsum_i1 hsum_i2
  have hm_i2 : m ∈ (gridPolygon v).edgeSet ℝ (i + 2) := hmid (i + 2) hi2_1 hi2_2
  have hsimp : (gridPolygon v).IsSimple ℝ := by
    rw [← hLv]
    exact ((isGridPolygon_def 2 L).mp hL).1
  have hne : i ≠ i + 2 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_add] at hval
    omega
  have hinter := hsimp.eq_vertex_of_mem_edgeSet hne hm_i hm_i2
  have hex : ∃ k : Fin 4, m = gridPolygon v k := by
    rcases hinter with ⟨_, hm_eq⟩ | ⟨_, hm_eq⟩
    · exact ⟨i + 2, hm_eq⟩
    · exact ⟨i, hm_eq⟩
  rcases hex with ⟨k, hk⟩
  have h0_eq : m 0 = (gridPolygon v k) 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hk
  rw [gridPolygon_apply, gridPoint_apply_zero] at h0_eq
  have hm0 : m 0 = 3 / 2 := rfl
  rw [hm0] at h0_eq
  have hZ : 2 * (v k).1 = 3 := by
    exact_mod_cast (show (2 : ℝ) * ((v k).1 : ℝ) = 3 by linarith)
  omega

/-- Exact value of the extremal sequence $a(2) = 4$. -/
theorem seqA_two : seqA 2 = 4 := by
  refine le_antisymm ?_ four_le_seqA_two
  refine seqA_le_of_forall fun L hL ↦ ?_
  obtain ⟨v, hv_inj, hv_mem, hLv⟩ := hL.exists_coord_fun
  have hgrid : gridSqSum v ≤ 4 := by
    rw [gridSqSum_def]
    calc
      ∑ i : Fin (2 * 2), (((v (finRotate (2 * 2) i)).1 - (v i).1).natAbs ^ 2 +
          ((v (finRotate (2 * 2) i)).2 - (v i).2).natAbs ^ 2)
        ≤ ∑ _i : Fin (2 * 2), 1 :=
          Finset.sum_le_sum fun i _ ↦ two_gridPolygon_edge_sq_le_one hL hv_inj hv_mem hLv i
      _ = 4 := by simp [Finset.sum_const]
  rw [hLv, sqEdgeSum_gridPolygon]
  exact_mod_cast hgrid

/-- Exact value of the proper extremal sequence $a_0(2) = 4$. -/
theorem seqA0_two : seqA0 2 = 4 :=
  le_antisymm ((seqA0_le_seqA 2).trans seqA_two.le) four_le_seqA0_two

/-! ### Fast decidable boolean checkers for explicit lattice cycles -/

private def checkEdgePrim (e : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  decide (Int.gcd (e.2.1 - e.1.1) (e.2.2 - e.1.2) = 1)

private lemma isPrimitiveStep_of_checkEdgePrim {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (h : checkEdgePrim e = true) : IsPrimitiveStep e.1 e.2 := by
  rw [isPrimitiveStep_def]
  exact of_decide_eq_true h

private def checkCrossBool (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma checkCrossBool_eq (a b c : ℤ × ℤ) :
    checkCrossBool a b c = latticeCross a b c := by
  rw [checkCrossBool, latticeCross_def]

private def checkSegCrossBool (e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2 ||
    !(decide (checkCrossBool e₂.1 e₂.2 e₁.1 * checkCrossBool e₂.1 e₂.2 e₁.2 < 0) &&
      decide (checkCrossBool e₁.1 e₁.2 e₂.1 * checkCrossBool e₁.1 e₁.2 e₂.2 < 0))

private lemma not_latticeSegmentsCross_of_checkSegCrossBool {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (h : checkSegCrossBool e₁ e₂ = true) : ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  simp only [checkSegCrossBool, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, checkCrossBool_eq] at h
  rcases h with (((h1 | h2) | h3) | h4) | (h5 | h6)
  · exact not_latticeSegmentsCross_of_shared (Or.inl h1)
  · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inl h2))
  · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inr (Or.inl h3)))
  · exact not_latticeSegmentsCross_of_shared (Or.inr (Or.inr (Or.inr h4)))
  · rw [latticeSegmentsCross_def]
    exact fun hc ↦ h5 hc.1
  · rw [latticeSegmentsCross_def]
    exact fun hc ↦ h6 hc.2

private def fastCycleEdges : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | x :: xs => (x :: xs).zip (xs ++ [x])

private lemma fastCycleEdges_eq (xs : List (ℤ × ℤ)) :
    fastCycleEdges xs = cycleEdges xs := by
  rw [cycleEdges_def]
  cases xs <;> rfl

private def fastEdgeSqLen (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  (e.2.1 - e.1.1).natAbs ^ 2 + (e.2.2 - e.1.2).natAbs ^ 2

private def fastCycleSqSum (xs : List (ℤ × ℤ)) : ℕ :=
  ((fastCycleEdges xs).map fastEdgeSqLen).sum

private lemma fastCycleSqSum_eq (xs : List (ℤ × ℤ)) :
    fastCycleSqSum xs = cycleSqSum xs := by
  have h1 : fastEdgeSqLen = edgeSqLen := by
    funext ⟨p, q⟩
    rw [fastEdgeSqLen, edgeSqLen_def]
  rw [fastCycleSqSum, cycleSqSum_def, fastCycleEdges_eq, h1]

private def checkGridPt (n : ℕ) (p : ℤ × ℤ) : Bool :=
  decide (1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) ∧ 1 ≤ p.2 ∧ p.2 ≤ (n : ℤ))

private def checkGridList (n : ℕ) (xs : List (ℤ × ℤ)) : Bool :=
  let es := fastCycleEdges xs
  xs.length == n * n && decide xs.Nodup &&
    xs.all (checkGridPt n) &&
    es.all checkEdgePrim &&
    es.all (fun e₁ ↦ es.all (fun e₂ ↦ checkSegCrossBool e₁ e₂))

private lemma checkGridList_props {n : ℕ} (xs : List (ℤ × ℤ))
    (hchk : checkGridList n xs = true) :
    xs.Nodup ∧ (∀ p ∈ xs, p ∈ gridFinset n) ∧
      (∀ e ∈ cycleEdges xs, IsPrimitiveStep e.1 e.2) ∧
      (∀ e₁ ∈ cycleEdges xs, ∀ e₂ ∈ cycleEdges xs,
        e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  simp only [checkGridList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    fastCycleEdges_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hnd⟩, hpt⟩, hprim⟩, hcross⟩
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hpt p hp
    rw [checkGridPt, decide_eq_true_eq] at hp'
    exact mem_gridFinset_iff.mpr hp'
  · exact fun e he ↦ isPrimitiveStep_of_checkEdgePrim (hprim e he)
  · exact fun e₁ he₁ e₂ he₂ _ ↦
      not_latticeSegmentsCross_of_checkSegCrossBool (hcross e₁ he₁ e₂ he₂)

private lemma isGridPolygon_of_checkGridList {n : ℕ} (hn : 3 ≤ n * n) (xs : List (ℤ × ℤ))
    (hlen : xs.length = n * n) (hchk : checkGridList n xs = true) :
    IsGridPolygon n (gridPolygon (listToCycle xs hlen)) := by
  obtain ⟨hnd, hmem, hprim, hnocross⟩ := checkGridList_props xs hchk
  exact isGridPolygon_listToCycle hn xs hlen hnd hmem hprim hnocross

private def checkTripleAt (xs : List (ℤ × ℤ)) (n i : ℕ) : Bool :=
  match xs[i]?, xs[(i + 1) % n]?, xs[(i + 2) % n]? with
  | some a, some b, some c => checkCrossBool a b c != 0
  | _, _, _ => false

private def checkProperGridList (n : ℕ) (xs : List (ℤ × ℤ)) : Bool :=
  checkGridList n xs && (List.range (n * n)).all (checkTripleAt xs (n * n))

private lemma finRotate_val_of_two_le {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (finRotate N i).1 = (i.1 + 1) % N := by
  rw [finRotate_apply, Fin.val_add]
  simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]

private lemma isProperGridPolygon_of_checkProperGridList {n : ℕ} (hn : 3 ≤ n * n)
    (xs : List (ℤ × ℤ)) (hlen : xs.length = n * n)
    (hchk : checkProperGridList n xs = true) :
    IsProperGridPolygon n (gridPolygon (listToCycle xs hlen)) := by
  simp only [checkProperGridList, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hnd, hmem, hprim, hnocross⟩ := checkGridList_props xs hchk.1
  refine isProperGridPolygon_listToCycle hn xs hlen hnd hmem hprim hnocross fun t ht ↦ ?_
  rcases (mem_cycleTriples_iff hlen (by omega)).mp ht with ⟨i, rfl⟩
  have hi_mem : i.1 ∈ List.range (n * n) := List.mem_range.mpr i.2
  have htrip := hchk.2 i.1 hi_mem
  have hN2 : 2 ≤ n * n := by omega
  have hrot1 : (finRotate (n * n) i).1 = (i.1 + 1) % (n * n) := finRotate_val_of_two_le hN2 i
  have hrot2 : (finRotate (n * n) (finRotate (n * n) i)).1 = (i.1 + 2) % (n * n) := by
    rw [finRotate_val_of_two_le hN2, hrot1, Nat.mod_add_mod]
  have h0 : xs[i.1]? = some (listToCycle xs hlen i) := by
    rw [List.getElem?_eq_getElem (by omega), listToCycle_def]
  have h1 : xs[(i.1 + 1) % (n * n)]? = some (listToCycle xs hlen (finRotate (n * n) i)) := by
    have hlt : (i.1 + 1) % (n * n) < xs.length := by
      rw [hlen]
      exact Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hlt, listToCycle_def]
    congr 2
    exact hrot1.symm
  have h2 : xs[(i.1 + 2) % (n * n)]? =
      some (listToCycle xs hlen (finRotate (n * n) (finRotate (n * n) i))) := by
    have hlt : (i.1 + 2) % (n * n) < xs.length := by
      rw [hlen]
      exact Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hlt, listToCycle_def]
    congr 2
    exact hrot2.symm
  rw [checkTripleAt, h0, h1, h2] at htrip
  dsimp only at htrip
  rw [bne_iff_ne, checkCrossBool_eq] at htrip
  exact htrip

/-! ### Explicit witnesses for `n = 3, 4, 6` -/

/-- Explicit simple $3 \times 3$ full-grid vertex cycle with squared edge-length sum $10$. -/
def witness3 : List (ℤ × ℤ) :=
  [(1, 1), (1, 2), (1, 3), (2, 3), (3, 3), (3, 2), (3, 1), (2, 2), (2, 1)]

/-- Definitional equation for `witness3`. -/
lemma witness3_def :
    witness3 = [(1, 1), (1, 2), (1, 3), (2, 3), (3, 3), (3, 2), (3, 1), (2, 2), (2, 1)] := by
  rfl

/-- Embedded simple $3 \times 3$ grid polygon from `witness3`. -/
noncomputable def polygon3 : Polygon (EuclideanSpace ℝ (Fin 2)) (3 * 3) :=
  gridPolygon (listToCycle witness3 (by decide))

/-- Definitional equation for `polygon3`. -/
lemma polygon3_def : polygon3 = gridPolygon (listToCycle witness3 (by decide)) := by rfl

/-- `polygon3` is a valid simple grid polygon on $\mathcal{A}_3$. -/
theorem isGridPolygon_polygon3 : IsGridPolygon 3 polygon3 := by
  rw [polygon3_def]
  exact isGridPolygon_of_checkGridList (by decide) witness3 (by decide) (by decide)

/-- Squared edge-length sum of `polygon3` equals `10`. -/
theorem sqEdgeSum_polygon3 : sqEdgeSum polygon3 = 10 := by
  rw [polygon3_def, sqEdgeSum_gridPolygon, gridSqSum_listToCycle, ← fastCycleSqSum_eq]
  have h10 : fastCycleSqSum witness3 = 10 := by decide
  rw [h10]
  norm_num

/-- Lower bound $10 \le a(3)$. -/
theorem ten_le_seqA_three : 10 ≤ seqA 3 := by
  have h := sqEdgeSum_le_seqA isGridPolygon_polygon3
  rw [sqEdgeSum_polygon3] at h
  exact_mod_cast h

/-- Explicit simple $4 \times 4$ full-grid vertex cycle with squared edge-length sum $36$. -/
def witness4 : List (ℤ × ℤ) :=
  [(1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (3, 3), (4, 2), (4, 3),
   (4, 4), (2, 3), (3, 4), (2, 4), (1, 4), (2, 2), (1, 3), (1, 2)]

/-- Definitional equation for `witness4`. -/
lemma witness4_def :
    witness4 =
      [(1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (3, 3), (4, 2), (4, 3),
       (4, 4), (2, 3), (3, 4), (2, 4), (1, 4), (2, 2), (1, 3), (1, 2)] := by
  rfl

/-- Embedded simple $4 \times 4$ grid polygon from `witness4`. -/
noncomputable def polygon4 : Polygon (EuclideanSpace ℝ (Fin 2)) (4 * 4) :=
  gridPolygon (listToCycle witness4 (by decide))

/-- Definitional equation for `polygon4`. -/
lemma polygon4_def : polygon4 = gridPolygon (listToCycle witness4 (by decide)) := by rfl

/-- `polygon4` is a valid simple grid polygon on $\mathcal{A}_4$. -/
theorem isGridPolygon_polygon4 : IsGridPolygon 4 polygon4 := by
  rw [polygon4_def]
  exact isGridPolygon_of_checkGridList (by decide) witness4 (by decide) (by decide)

/-- Squared edge-length sum of `polygon4` equals `36`. -/
theorem sqEdgeSum_polygon4 : sqEdgeSum polygon4 = 36 := by
  rw [polygon4_def, sqEdgeSum_gridPolygon, gridSqSum_listToCycle, ← fastCycleSqSum_eq]
  have h36 : fastCycleSqSum witness4 = 36 := by decide
  rw [h36]
  norm_num

/-- Lower bound $36 \le a(4)$. -/
theorem thirtySix_le_seqA_four : 36 ≤ seqA 4 := by
  have h := sqEdgeSum_le_seqA isGridPolygon_polygon4
  rw [sqEdgeSum_polygon4] at h
  exact_mod_cast h

/-- Explicit proper simple $4 \times 4$ full-grid vertex cycle with squared sum $20$. -/
def proper4 : List (ℤ × ℤ) :=
  [(1, 1), (1, 2), (2, 3), (1, 3), (1, 4), (2, 4), (3, 3), (3, 4),
   (4, 4), (4, 3), (3, 2), (4, 2), (4, 1), (3, 1), (2, 2), (2, 1)]

/-- Definitional equation for `proper4`. -/
lemma proper4_def :
    proper4 =
      [(1, 1), (1, 2), (2, 3), (1, 3), (1, 4), (2, 4), (3, 3), (3, 4),
       (4, 4), (4, 3), (3, 2), (4, 2), (4, 1), (3, 1), (2, 2), (2, 1)] := by
  rfl

/-- Embedded proper simple $4 \times 4$ grid polygon from `proper4`. -/
noncomputable def properPolygon4 : Polygon (EuclideanSpace ℝ (Fin 2)) (4 * 4) :=
  gridPolygon (listToCycle proper4 (by decide))

/-- Definitional equation for `properPolygon4`. -/
lemma properPolygon4_def :
    properPolygon4 = gridPolygon (listToCycle proper4 (by decide)) := by rfl

/-- `properPolygon4` is a valid proper simple grid polygon on $\mathcal{A}_4$. -/
theorem isProperGridPolygon_properPolygon4 : IsProperGridPolygon 4 properPolygon4 := by
  rw [properPolygon4_def]
  exact isProperGridPolygon_of_checkProperGridList (by decide) proper4 (by decide) (by decide)

/-- Squared edge-length sum of `properPolygon4` equals `20`. -/
theorem sqEdgeSum_properPolygon4 : sqEdgeSum properPolygon4 = 20 := by
  rw [properPolygon4_def, sqEdgeSum_gridPolygon, gridSqSum_listToCycle, ← fastCycleSqSum_eq]
  have h20 : fastCycleSqSum proper4 = 20 := by decide
  rw [h20]
  norm_num

/-- Lower bound $20 \le a_0(4)$. -/
theorem twenty_le_seqA0_four : 20 ≤ seqA0 4 := by
  have h := sqEdgeSum_le_seqA0 isProperGridPolygon_properPolygon4
  rw [sqEdgeSum_properPolygon4] at h
  exact_mod_cast h

/-- Explicit proper simple $6 \times 6$ full-grid vertex cycle with squared sum $142$. -/
def proper6 : List (ℤ × ℤ) :=
  [(1, 1), (1, 2), (2, 3), (1, 3), (1, 4), (2, 4), (1, 5), (1, 6), (3, 3),
   (2, 5), (4, 2), (3, 4), (4, 3), (2, 6), (5, 2), (3, 5), (4, 4), (3, 6),
   (4, 6), (4, 5), (5, 6), (6, 6), (6, 5), (5, 5), (6, 4), (6, 3), (5, 4),
   (6, 2), (5, 3), (6, 1), (5, 1), (3, 2), (4, 1), (3, 1), (2, 2), (2, 1)]

/-- Definitional equation for `proper6`. -/
lemma proper6_def :
    proper6 =
      [(1, 1), (1, 2), (2, 3), (1, 3), (1, 4), (2, 4), (1, 5), (1, 6), (3, 3),
       (2, 5), (4, 2), (3, 4), (4, 3), (2, 6), (5, 2), (3, 5), (4, 4), (3, 6),
       (4, 6), (4, 5), (5, 6), (6, 6), (6, 5), (5, 5), (6, 4), (6, 3), (5, 4),
       (6, 2), (5, 3), (6, 1), (5, 1), (3, 2), (4, 1), (3, 1), (2, 2), (2, 1)] := by
  rfl

/-- Embedded proper simple $6 \times 6$ grid polygon from `proper6`. -/
noncomputable def properPolygon6 : Polygon (EuclideanSpace ℝ (Fin 2)) (6 * 6) :=
  gridPolygon (listToCycle proper6 (by decide))

/-- Definitional equation for `properPolygon6`. -/
lemma properPolygon6_def :
    properPolygon6 = gridPolygon (listToCycle proper6 (by decide)) := by rfl

/-- `properPolygon6` is a valid proper simple grid polygon on $\mathcal{A}_6$. -/
theorem isProperGridPolygon_properPolygon6 : IsProperGridPolygon 6 properPolygon6 := by
  rw [properPolygon6_def]
  exact isProperGridPolygon_of_checkProperGridList (by decide) proper6 (by decide) (by decide)

/-- Squared edge-length sum of `properPolygon6` equals `142`. -/
theorem sqEdgeSum_properPolygon6 : sqEdgeSum properPolygon6 = 142 := by
  rw [properPolygon6_def, sqEdgeSum_gridPolygon, gridSqSum_listToCycle, ← fastCycleSqSum_eq]
  have h142 : fastCycleSqSum proper6 = 142 := by decide
  rw [h142]
  norm_num

/-- Lower bound $142 \le a_0(6)$. -/
theorem oneFourTwo_le_seqA0_six : 142 ≤ seqA0 6 := by
  have h := sqEdgeSum_le_seqA0 isProperGridPolygon_properPolygon6
  rw [sqEdgeSum_properPolygon6] at h
  exact_mod_cast h

/-! ### First-approximation lower bound for all `n ≥ 2` -/

/-- Lower bound $\beta(n) \le a(n)$ over $\mathbb{Z}$ for all $n \ge 2$. -/
theorem seqBeta_le_seqA {n : ℕ} (hn : 2 ≤ n) : seqBeta n ≤ (seqA n : ℤ) := by
  rcases eq_or_ne n 2 with rfl | hn2
  · have h4 := four_le_seqA_two
    rw [seqBeta_two]
    omega
  rcases eq_or_ne n 3 with rfl | hn3
  · have h10 := ten_le_seqA_three
    rw [seqBeta_three]
    omega
  rcases eq_or_ne n 4 with rfl | hn4
  · have h36 := thirtySix_le_seqA_four
    rw [seqBeta_four]
    omega
  rw [← fjordFormula_one_one n]
  exact fjordFormula_le_seqA (by omega) le_rfl (by omega) le_rfl (by omega)

/-- Real-valued lower bound $(\beta(n) : \mathbb{R}) \le (a(n) : \mathbb{R})$ for all
$n \ge 2$. -/
theorem seqBeta_le_seqA_real {n : ℕ} (hn : 2 ≤ n) : (seqBeta n : ℝ) ≤ (seqA n : ℝ) := by
  exact_mod_cast seqBeta_le_seqA hn

/-- Lower bound $98 \le a(5)$. -/
theorem ninetyEight_le_seqA_five : 98 ≤ seqA 5 := by
  have h := seqBeta_le_seqA (n := 5) (by decide)
  rw [seqBeta_five] at h
  exact_mod_cast h

/-- Lower bound $232 \le a(6)$. -/
theorem twoThreeTwo_le_seqA_six : 232 ≤ seqA 6 := by
  have h := seqBeta_le_seqA (n := 6) (by decide)
  rw [seqBeta_six] at h
  exact_mod_cast h

end Papers.arxiv_2311_03011
